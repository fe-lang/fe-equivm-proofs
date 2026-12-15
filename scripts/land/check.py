#!/usr/bin/env python3
"""check.py: the static checks and the verdict of a landing (land.sh runs these).

  check.py static RUN REPO BASE MERGE [--all-stages]   checks on the diff BASE..MERGE; writes RUN/static.json and prints
                                                        shell assignments `nreasons=N` and `stages='…'`
  check.py machine RUN BEFORE_DIR AFTER_DIR             byte-for-byte comparison of two machine-stage runs; writes RUN/machine.json
  check.py elab RUN BEFORE_DIR AFTER_DIR                the audited statements of two built trees (stage elab); writes RUN/elab.json
  check.py healthy [--names FILE] KIND DIR              exit 0 if the run of stage KIND in DIR is complete and healthy (elab: and has
                                                        every name of FILE)
  check.py report [--dry] [--landings FILE] RUN         the verdict from RUN's facts; unless --dry writes RUN/REPORT.md and
                                                        RUN/verdict.json (and appends a line to FILE); prints the verdict

A run directory holds the facts: meta.tsv (key TAB value; the last of a key wins), static.json,
table.json, machine.json, elab.json, census.json, and e2e-after/e2e.json."""
import argparse
import difflib
import fcntl
import hashlib
import json
import os
import re
import subprocess
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import landlib  # noqa: E402
import stmts  # noqa: E402

AUDIT = 'scripts/expected/audit.txt'
AUDIT_LEAN = 'scripts/Audit.lean'
STAGES = ('elab', 'passtable', 'machine', 'link2census', 'e2e')
MARKER = {'elab': 'EDONE', 'passtable': 'ALLDONE', 'machine': 'MDONE', 'link2census': 'LDONE', 'e2e': 'EDONE'}
FORBIDDEN = re.compile(r'sorry|native_decide|maxHeartbeats|maxRecDepth|implemented_by|unsafe |@\[extern')
AXIOM = re.compile(r'^\s*(?:(?:private|protected|noncomputable)\s+)*axiom\b')
CREDIT = re.compile(r'co-authored|claude|codex|generated with|anthropic', re.I)
STD = r'(?:Classical\.choice|Quot\.sound|propext)'
CLEAN_AUDIT_LINE = re.compile(r'^\S+: \[(?:' + STD + r'(?:, ' + STD + r')*)?\] \+ 0 native_decide$')
SHOW = 40  # lines of a list shown in the report
CHAIN = os.environ.get('LAND_CHAIN', 'chain')


def env(name):
    return os.environ[name]


def git(repo, *args, check=True):
    r = subprocess.run(['git', '-C', repo, *args], capture_output=True, text=True, errors='replace')
    if check and r.returncode:
        sys.exit(f'git {" ".join(args)}: {r.stderr.strip()}')
    return r.stdout


def show(repo, rev, path):
    r = subprocess.run(['git', '-C', repo, 'show', f'{rev}:{path}'], capture_output=True, text=True, errors='replace')
    return r.stdout if r.returncode == 0 else ''


def read_json(path):
    try:
        with open(path) as f:
            return json.load(f)
    except (OSError, ValueError):
        return None


def write_json(path, data):
    with open(path, 'w') as f:
        json.dump(data, f, indent=1)
        f.write('\n')


def meta_of(run):
    m = {'tips': []}
    try:
        for line in open(os.path.join(run, 'meta.tsv')):
            p = line.rstrip('\n').split('\t')
            if p[0] == 'tip':
                m['tips'].append({'name': p[1], 'sha': p[2]})
            elif len(p) >= 2:
                m[p[0]] = p[1]
    except OSError:
        pass
    return m


# ---------------------------------------------------------------- static

def added_lines(repo, base, merge):
    """(path, line number, text) of every line the diff adds, except in the audit file."""
    out = git(repo, 'diff', '-U0', '--no-renames', '--no-color', base, merge, '--', '.', f':(exclude){AUDIT}')
    path, ln, header = None, 0, True
    res = []
    for line in out.split('\n'):
        if line.startswith('diff --git '):
            path, header = None, True
        elif header and line.startswith('+++ '):
            path = line[len('+++ b/'):] if line.startswith('+++ b/') else None
        elif line.startswith('@@'):
            header = False
            ln = int(re.match(r'@@ -\d+(?:,\d+)? \+(\d+)', line).group(1))
        elif not header and line.startswith('+') and path:
            res.append((path, ln, line[1:]))
            ln += 1
    return res


def audit_skeleton(text):
    """Audit.lean without comments, imports and the contents of its name lists (a `[…]` of strings or ``names)."""
    clean, _ = stmts.lex(text)
    clean = '\n'.join(line for line in clean.split('\n') if not line.startswith('import '))
    item = r'(?:"[^"\n]*"|``[^\s,\[\]]+)'
    clean = re.sub(r'\[\s*' + item + r'(?:\s*,\s*' + item + r')*\s*,?\s*\]', '[L]', clean)
    return ' '.join(clean.split())


def lines_of(text):
    return [line for line in text.split('\n') if line]


def import_closure(repo, rev, roots):
    """The Lean files of the repository at rev that match `roots` or that such a file imports, directly or not."""
    files = {f: sha for f, sha in stmts.sources(repo, rev, scripts=True).items()}
    text = stmts.blobs(repo, set(files.values()))
    todo, seen = [f for f in files if roots.search(f)], set()
    while todo:
        f = todo.pop()
        if f in files and f not in seen:
            seen.add(f)
            todo += [m.replace('.', '/') + '.lean' for m in landlib.header_imports(text[files[f]])]
    return seen


def static(args):
    repo, base, merge = args.repo, args.base, args.merge
    reasons = []

    def reason(code, text):
        reasons.append({'code': code, 'text': text})

    changed = [f for f in git(repo, 'diff', '--name-only', '--no-renames', base, merge).split('\n') if f]
    s = {'base': base, 'merge': merge, 'changed_files': changed,
         'diffstat': git(repo, 'diff', '--stat=120', '--no-renames', base, merge).rstrip('\n')}

    hold = re.compile(env('LAND_HOLD_PATHS'))
    s['hold_files'] = [f for f in changed if hold.search(f)]
    for f in s['hold_files']:
        reason('protected-file', f'touches {f}')

    if AUDIT_LEAN in changed:
        same = audit_skeleton(show(repo, base, AUDIT_LEAN)) == audit_skeleton(show(repo, merge, AUDIT_LEAN))
        s['audit_lean'] = 'name lists only' if same else 'logic changed'
        if not same:
            reason('audit-logic', f'{AUDIT_LEAN} changes outside its name lists')
    else:
        s['audit_lean'] = 'unchanged'

    s['forbidden'] = []
    for path, ln, text in added_lines(repo, base, merge):
        m = FORBIDDEN.search(text) or AXIOM.search(text)
        if m:
            s['forbidden'].append({'file': path, 'line': ln, 'match': m.group().strip() or 'axiom', 'text': text.strip()[:200]})
    for h in s['forbidden'][:SHOW]:
        reason('forbidden', f"added line {h['file']}:{h['line']} matches `{h['match']}`")
    if len(s['forbidden']) > SHOW:
        reason('forbidden', f"{len(s['forbidden']) - SHOW} more added lines match a forbidden construct")

    s['credits'] = []
    log = git(repo, 'log', '--format=%H%x1f%B%x1e', f'{base}..{merge}')
    for rec in log.split('\x1e'):
        sha, _, body = rec.strip('\n').partition('\x1f')
        hits = [line for line in body.split('\n') if CREDIT.search(line)]
        if sha and hits:
            s['credits'].append({'commit': sha, 'lines': hits[:5]})
            reason('credit', f'commit {sha[:9]} message has a credit line: {hits[0].strip()[:100]}')

    old, new = set(lines_of(show(repo, base, AUDIT))), set(lines_of(show(repo, merge, AUDIT)))
    name = lambda line: line.split(': ', 1)[0]
    s['audit_added'] = sorted(new - old, key=name)
    s['audit_removed'] = sorted(old - new, key=name)
    s['audit_changed'] = sorted({name(x) for x in s['audit_removed']} & {name(x) for x in s['audit_added']})
    for line in s['audit_removed']:
        reason('audit-removed', f'audit line {"changed" if name(line) in s["audit_changed"] else "removed"}: {name(line)}')
    s['audit_bad'] = [line for line in s['audit_added'] if not CLEAN_AUDIT_LINE.match(line)]
    for line in s['audit_bad']:
        reason('audit-axioms', f'added audit line lists an axiom beyond propext, Classical.choice, Quot.sound, or native_decide: {line[:160]}')

    s['stmts'] = stmts.compare(repo, base, merge)
    for h in s['stmts']['hold']:
        reason('statement', f'audited statement {h}')

    stages = {}
    for st in STAGES:
        hits, why = [], None
        if st == 'elab':
            hits, why = s['stmts']['undecided'], 'audited names without a declaration in the sources'
        else:
            pat = re.compile(env('LAND_STAGE_' + st.upper()))
            roots = os.environ.get('LAND_ROOTS_' + st.upper())
            deps = set()
            if roots and any(f.endswith('.lean') for f in changed):
                deps = import_closure(repo, base, re.compile(roots)) | import_closure(repo, merge, re.compile(roots))
            hits = [f for f in changed if pat.search(f) or f in deps]
        stages[st] = {'selected': bool(hits) or args.all_stages, 'forced': args.all_stages, 'paths': hits[:SHOW], 'npaths': len(hits), 'what': why or 'matching paths'}
    s['stages'] = stages
    # The names the stage elab reads: every audited one, `!` before those to compare with the definitions generated with them.
    audited = stmts.audit_names(repo, base) | stmts.audit_names(repo, merge)
    nowhere = {x['name'] for x in s['stmts']['not_found']}
    with open(os.path.join(args.run, 'elab-names'), 'w') as f:
        f.writelines(('!' if n in nowhere else '') + n + '\n' for n in sorted(audited))

    s['reasons'] = reasons
    write_json(os.path.join(args.run, 'static.json'), s)
    print(f'nreasons={len(reasons)}')
    print("stages='" + ' '.join(st for st in STAGES if stages[st]['selected']) + "'")


# ---------------------------------------------------------------- stage health and comparison

def part_fault(d, name):
    """Why the part `name` of the stage output d did not run well, or None."""
    base = os.path.join(d, name)
    rc = open(base + '.rc').read().strip() if os.path.exists(base + '.rc') else 'no exit status'
    if rc != 'rc=0':
        return rc
    if os.path.getsize(base + '.err') != 0:
        return f'stderr {os.path.getsize(base + ".err")} bytes'
    return None


def parts_of(d, prefix=''):
    try:
        return sorted(f[:-4] for f in os.listdir(d) if f.startswith(prefix) and f.endswith('.out'))
    except OSError:
        return []


def healthy(args):
    d = args.dir
    if not os.path.exists(os.path.join(d, MARKER[args.kind])):
        return 1
    if args.kind == 'e2e':
        r = read_json(os.path.join(d, 'e2e.json')) or {}
        with open(env('LAND_E2E_LIST'), 'rb') as f:
            return 0 if r.get('ok') and r.get('list_sha256') == hashlib.sha256(f.read()).hexdigest() else 1
    outs = parts_of(d)
    if not outs or any(part_fault(d, p) for p in outs):
        return 1
    if args.kind == 'elab':
        have = set(lines_of(open(os.path.join(d, 'NAMES')).read()))
        want = set(lines_of(open(args.names).read())) if args.names else set()
        # A name read with its generated definitions serves where the plain one is wanted.
        if any(n not in have and '!' + n not in have for n in want):
            return 1
        if len(read_elab(d)) != len({n.lstrip('!') for n in have}):
            return 1
    return 0


def read_elab(d):
    """{name: {kind, module, type, generated, n, text}} of a run of the stage elab (elab_stmts.lean); {kind: missing} for a missing one."""
    res = {}
    for line in open(os.path.join(d, 'elab.out'), encoding='utf-8'):
        p = line.rstrip('\n').split('\t')
        res[p[0]] = {'kind': 'missing'} if p[1] == 'missing' else dict(zip(('kind', 'module', 'type', 'generated', 'n', 'text'), p[1:]))
    return res


def elab(args):
    """Compare by elaborated statement the audited names whose declaration the sources do not show, and note where an
    audited statement elaborates differently although its text is the same."""
    s = read_json(os.path.join(args.run, 'static.json'))
    a, b = read_elab(args.before), read_elab(args.after)
    missing = {'kind': 'missing'}
    out = {'before': args.before, 'after': args.after, 'compared': [], 'hold': [], 'drift': []}
    for x in s['stmts']['not_found']:
        n = x['name']
        ea, eb = a.get(n, missing), b.get(n, missing)
        if eb['kind'] == 'missing':
            st = 'missing' + ('' if ea['kind'] != 'missing' else ' at the base too')
        elif not x['audited_at_a']:
            st = 'added'
        elif ea['kind'] == 'missing':
            st = 'missing at the base'
        elif ea['kind'] != eb['kind']:
            st = f"changed: a {ea['kind']} before, a {eb['kind']} now"
        elif ea['type'] != eb['type']:
            st = 'changed'
        elif ea['generated'] != eb['generated']:
            st = f"changed: the same statement, but the definitions generated with it differ ({ea['n']} before, {eb['n']} now)"
        else:
            st = 'unchanged'
        out['compared'].append({'name': n, 'status': st, 'before': ea, 'after': eb})
        if st not in ('unchanged', 'added'):
            out['hold'].append(f'{n} {st} (elaborated; no declaration in the sources)')
    # Every name audited at either side is in the environment there, and the texts compared above say the same thing.
    done = {x['name'] for x in s['stmts']['not_found']} | {x['name'] for k in ('changed', 'added', 'removed') for x in s['stmts'][k]}
    out['drift'] = sorted(n for n in a.keys() & b.keys() - done if a[n].get('type') != b[n].get('type'))
    write_json(os.path.join(args.run, 'elab.json'), out)


def machine(args):
    out = {'before': args.before, 'after': args.after, 'files': []}
    names = sorted({f for d in (args.before, args.after) for f in os.listdir(d) if f.endswith(('.out', '.err', '.rc'))})
    for f in names:
        pb, pa = os.path.join(args.before, f), os.path.join(args.after, f)
        if not (os.path.exists(pb) and os.path.exists(pa)):
            out['files'].append({'file': f, 'status': 'missing before' if not os.path.exists(pb) else 'missing after'})
            continue
        a, b = open(pb, 'rb').read(), open(pa, 'rb').read()
        if a == b:
            out['files'].append({'file': f, 'status': 'identical', 'bytes': len(a)})
            continue
        la, lb = a.decode('utf-8', 'replace').split('\n'), b.decode('utf-8', 'replace').split('\n')
        diff = [d for d in difflib.unified_diff(la, lb, 'before', 'after', lineterm='', n=0) if not d.startswith(('---', '+++', '@@'))]
        out['files'].append({'file': f, 'status': 'differs', 'changed_lines': len(diff), 'sample': [d[:300] for d in diff[:12]]})
    for side, d in (('before', args.before), ('after', args.after)):
        out[side + '_healthy'] = healthy(argparse.Namespace(kind='machine', dir=d, names=None)) == 0
    out['identical'] = all(f['status'] == 'identical' for f in out['files']) and bool(out['files'])
    write_json(os.path.join(args.run, 'machine.json'), out)


# ---------------------------------------------------------------- verdict and report

def verdict_of(run):
    """(verdict, reasons, notes) from the facts in run."""
    m = meta_of(run)
    s = read_json(os.path.join(run, 'static.json')) or {}
    reasons, notes = [], []
    if m.get('error'):
        return 'ERROR', [m['error']], notes
    if m.get('conflict') is not None:
        return 'HOLD', [f"merge conflict in: {m['conflict'] or '(see land.log)'}"], notes
    reasons += [r['text'] for r in s.get('reasons', [])]
    stages = [st for st in STAGES if s.get('stages', {}).get(st, {}).get('selected')]
    ran = m.get('build') == 'ran'
    if m.get('build') == 'skipped':
        undecided = s.get('stmts', {}).get('undecided')
        if undecided:
            notes.append(f"audited statements not compared, since only a built environment has them: {len(undecided)} ({', '.join(undecided[:3])})")
        if m.get('static_only') == 'yes':
            notes.append('static checks only: nothing was built, audited or run on the corpus')
            if not reasons:
                return 'PREVIEW', [], notes
        else:
            notes.append('build, audit and corpus runs skipped: static reasons above (use --build-anyway to run them)')
    elif ran:
        if m.get('base_build_rc', '0') != '0':
            return 'ERROR', [f"the base does not build (rc {m['base_build_rc']}; see build-base.log)"], notes
        if m.get('build_rc') != '0':
            reasons.append(f"build failed (rc {m.get('build_rc')}; see build.log)")
        elif m.get('audit_rc') != '0':
            reasons.append(f"scripts/check_audit.sh failed (rc {m.get('audit_rc')}; see audit.log)")
        else:
            for st, why in (('elab', elab_reasons), ('passtable', table_reasons), ('machine', machine_reasons), ('link2census', census_reasons), ('e2e', e2e_reasons)):
                if st in stages:
                    reasons += why(run)
            drift = (read_json(os.path.join(run, 'elab.json')) or {}).get('drift')
            if drift:
                notes.append(f"{len(drift)} audited statements have the same text and elaborate to another term (a changed `variable`, `open`, notation "
                             f"or helper): {', '.join(drift[:5])}{', …' if len(drift) > 5 else ''}")
    else:
        return 'ERROR', ['the run did not finish'], notes
    if m.get('push_result') == 'stale':
        return 'STALE', [f"push of {m.get('merge', '')[:9]} rejected: {CHAIN} moved"], notes
    if m.get('push_result') == 'error':
        return 'ERROR', [f"push failed: {m.get('push_error', '')}"], notes
    if not reasons and m.get('push_requested') == 'yes' and m.get('chain_at_end') not in (None, '', m.get('base')):
        return 'STALE', [f"{CHAIN} is now {m['chain_at_end'][:9]}, not the base {m['base'][:9]}"], notes
    if m.get('chain_at_end') not in (None, '', m.get('base')):
        notes.append(f"{CHAIN} is now {m['chain_at_end'][:9]}, not the base {m['base'][:9]}")
    return ('HOLD' if reasons else 'CLEAN'), reasons, notes


def expected_parts():
    return len(env('LAND_PT_PARTS').split())


def table_reasons(run):
    t = read_json(os.path.join(run, 'table.json'))
    if not t:
        return ['PassTable comparison missing: the table did not complete (see land.log)']
    r = []
    want, parts = int(env('LAND_EXPECT_SIDECARS')), expected_parts()
    for side in ('before', 'after'):
        h = t[side]
        if not h['complete']:
            r.append(f'PassTable {side}: no ALLDONE in {h["dir"]}')
        if len(h['parts']) != parts:
            r.append(f'PassTable {side}: {len(h["parts"])} parts, expected {parts}')
        for p in h['parts']:
            if p['rc'] != 'rc=0' or p['err_bytes'] != 0:
                r.append(f'PassTable {side} part {p["part"]}: {p["rc"]}, stderr {p["err_bytes"]} bytes')
        if t['sidecars_' + side] != want:
            r.append(f"PassTable {side}: {t['sidecars_' + side]} sidecars, expected {want}")
    if t['lost_accepted']:
        r.append(f"sidecars accepted before and refused now: {len(t['lost_accepted'])} ({', '.join(t['lost_accepted'][:5])})")
    if t['worse_kinds']:
        r.append(f"sidecars with a refused kind after that was not refused before: {len(t['worse_kinds'])} ({t['worse_kinds'][:3]})")
    if t['fn_lost']:
        r.append(f"function steps accepted alone before and refused now: {len(t['fn_lost'])} ({', '.join(t['fn_lost'][:3])})")
    return r


def machine_reasons(run):
    t = read_json(os.path.join(run, 'machine.json'))
    if not t:
        return ['machine-side comparison missing: the stage did not complete (see land.log)']
    r = []
    for side in ('before', 'after'):
        if not t[side + '_healthy']:
            r.append(f'machine stage {side}: a part failed or has stderr ({t[side]})')
    for f in t['files']:
        if f['status'] != 'identical':
            r.append(f"machine-side output {f['file']}: {f['status']}" + (f" ({f['changed_lines']} lines)" if 'changed_lines' in f else ''))
    return r


def elab_reasons(run):
    t = read_json(os.path.join(run, 'elab.json'))
    if not t:
        return ['audited statements that only the built environment has were not compared: the stage elab did not complete (see land.log)']
    return [f'audited statement {h}' for h in t['hold']]


def census_reasons(run):
    after = os.path.join(run, 'link2census-after')
    t = read_json(os.path.join(run, 'census.json'))
    if not t:
        return ['link-2 census comparison missing: the stage did not complete (see land.log)']
    r = []
    for side in ('before', 'after'):
        d = os.path.join(run, 'link2census-' + side)
        if not os.path.exists(os.path.join(d, MARKER['link2census'])):
            r.append(f'link-2 census {side}: did not finish')
        r += [f'link-2 census {side} {p}: {why}' for p in parts_of(d, 'census-') if (why := part_fault(d, p))]
        want = len(lines_of(open(os.path.join(d, 'ROOTS')).read()))
        if t['contracts_' + side] + len(t['errors_' + side]) != want:
            r.append(f"link-2 census {side}: {t['contracts_' + side]} contracts and {len(t['errors_' + side])} not read, of {want} records")
    if not t['same_roots']:
        r.append('link-2 census: the records read before and after differ')
    for k, what in (('plan', 'plans accepted before and refused now'), ('covered', 'plans covered before and not now'), ('arm', 'arms accepted before and refused now'),
                    ('init', 'inits accepted before and refused now'), ('check', 'whole checks true before and false now')):
        lost = t['kinds'][k]['lost']
        if lost:
            r.append(f"link 2, {what}: {len(lost)} ({'; '.join(lost[:3])})")
    for k, what in (('mismatches', "verdicts the census's own mirror disagrees with"), ('errors', 'contracts not read')):
        new = sorted(set(t[k + '_after']) - set(t[k + '_before']))
        if new:
            r.append(f"link-2 census, new {what}: {len(new)} ({'; '.join(new[:3])})")
    tests = parts_of(after, 'test-')
    r += [f'link-2 checker test {p[len("test-"):]} failed: {why}' for p in tests if (why := part_fault(after, p))]
    gone = sorted(set(parts_of(os.path.join(run, 'link2census-before'), 'test-')) - set(tests))
    r += [f'link-2 checker test {p[len("test-"):]} is gone' for p in gone]
    return r


def e2e_reasons(run):
    t = read_json(os.path.join(run, 'e2e-after', 'e2e.json'))
    if not t:
        return ['end-to-end instances: no record, the stage did not complete (see land.log)']
    m = meta_of(run)
    r = [f'end-to-end instances: {e}' for e in t['errors']]
    if t['proofs']['tree'] != m.get('tree'):
        r.append(f"end-to-end instances: the record is of tree {t['proofs']['tree'][:12]}, not the merge's")
    for c in t['contracts']:
        if not c['ok']:
            r.append(f"end-to-end instance {c['contract']}: {'; '.join(c['errors'])[:400]}")
    if not r and not t['ok']:
        r.append('end-to-end instances: the record is not ok')
    return r


def lst(items, fmt=str, n=SHOW):
    out = [f'- {fmt(i)}' for i in items[:n]]
    if len(items) > n:
        out.append(f'- … and {len(items) - n} more')
    return out or ['- none']


def report(args):
    run = args.run
    verdict, reasons, notes = verdict_of(run)
    if args.dry:
        print(verdict)
        return
    m = meta_of(run)
    s = read_json(os.path.join(run, 'static.json')) or {}
    t = read_json(os.path.join(run, 'table.json'))
    mc = read_json(os.path.join(run, 'machine.json'))
    el = read_json(os.path.join(run, 'elab.json'))
    ce = read_json(os.path.join(run, 'census.json'))
    ee = read_json(os.path.join(run, 'e2e-after', 'e2e.json'))
    L = [f"# Landing {m.get('name', os.path.basename(run))}: {verdict}", '']
    L += [f"- base: `{m.get('base', '?')}` (tree `{m.get('base_tree', '?')[:12]}`)",
          *[f"- tip `{x['name']}`: `{x['sha']}`" for x in m['tips']],
          f"- merge: `{m.get('merge', '-')}` (tree `{m.get('tree', '-')[:12]}`), branch `{m.get('merge_branch', '-')}`, pushed: {m.get('merge_pushed', 'no')}",
          f"- pushed to {CHAIN}: {m.get('pushed', 'no')}" + (' (requested)' if m.get('push_requested') == 'yes' else ' (not requested)'),
          f"- stages: " + (', '.join(f"{st}{' (forced)' if v.get('forced') else ''}" for st, v in s.get('stages', {}).items() if v['selected']) or 'none'), '']
    L += ['## Verdict reasons', *lst(reasons, n=200), '']
    if notes:
        L += ['## Notes', *lst(notes), '']
    if 'diffstat' in s:
        L += ['## Diff `base..merge`', '```', *s['diffstat'].split('\n')[-60:], '```', '']
        L += ['## Stage selection']
        for st, v in s['stages'].items():
            L.append(f"- {st}: {'selected' if v['selected'] else 'not selected'}" + (f", {v['npaths']} {v['what']}, e.g. {', '.join(v['paths'][:4])}" if v['npaths'] else ''))
        L += ['', '## Static checks',
              f"- protected files touched: {', '.join(s['hold_files']) or 'none'}",
              f"- {AUDIT_LEAN}: {s['audit_lean']}",
              f"- forbidden constructs in added lines: {len(s['forbidden'])}", *[f"  - {h['file']}:{h['line']}: `{h['text'][:120]}`" for h in s['forbidden'][:SHOW]],
              f"- commits with a credit line: {len(s['credits'])}", *[f"  - {c['commit'][:9]}: {c['lines'][0].strip()[:100]}" for c in s['credits']],
              f"- audit lines: {len(s['audit_added'])} added, {len(s['audit_removed'])} removed or changed", '']
        L += [f"### Audit lines added ({len(s['audit_added'])})", *lst(s['audit_added'], lambda x: x.split(': ', 1)[0], 200)]
        L += [f"### Audit lines removed or changed ({len(s['audit_removed'])})", *lst(s['audit_removed'], lambda x: x, 200), '']
        st = s['stmts']
        L += [f"## Audited statements ({st['names']} names)",
              f"{len(st['unchanged'])} unchanged, {len(st['changed'])} changed, {len(st['added'])} added, {len(st['removed'])} removed, {len(st['not_found'])} not found; "
              f"{len(st['body_changed'])} with a changed definition body (information)"]
        for c in st['changed']:
            L += [f"### CHANGED `{c['name']}`", *[f"- old {d['file']}:{d['line']}: `{d['text']}`" for d in c['old']], *[f"- new {d['file']}:{d['line']}: `{d['text']}`" for d in c['new']]]
        L += [f"### Removed", *lst(st['removed'], lambda x: x['name']), '### Added', *lst(st['added'], lambda x: f"{x['name']} ({x['new'][0]['file']}:{x['new'][0]['line']})", 200),
              '### Not found', *lst(st['not_found'], lambda x: f"{x['name']} (missing at {x['missing_at']}, audited at base: {x['audited_at_a']})"),
              '### Definition bodies changed', *lst(st['body_changed']), '']
    if m.get('build') == 'ran':
        L += ['## Build and audit', f"- base build: rc {m.get('base_build_rc', 'not needed')}" + (' (baseline computed in this run)' if m.get('base_ran') == 'yes' else ''),
              f"- build: rc {m.get('build_rc')}", f"- audit (scripts/check_audit.sh): rc {m.get('audit_rc', 'not run')}", '']
    if el:
        L += ['## Statements compared by elaborated type (no declaration in the sources)', f"- before `{el['before']}`, after `{el['after']}`"]
        for x in el['compared']:
            L.append(f"- `{x['name']}`: {x['status']}")
            if x['status'].startswith('changed'):
                L += [f"  - old `{x['before'].get('type')}` `{x['before'].get('text', '')}`", f"  - new `{x['after'].get('type')}` `{x['after'].get('text', '')}`"]
        L += [f"- same text, another elaborated term (information): {len(el['drift'])}", *[f'  - {n}' for n in el['drift'][:SHOW]], '']
    if t:
        L += ['## PassTable', f"- before: `{t['before']['dir']}` ({t['before']['head']}); {m.get('passtable_before', '')}",
              f"- after: `{t['after']['dir']}` ({t['after']['head']}); {m.get('passtable_after', '')}",
              f"- sidecars {t['sidecars_before']} / {t['sidecars_after']}; accepted by the whole chain {t['accepted_before']} -> {t['accepted_after']}",
              f"- no refused place in the three groups {t['no_refused_group_before']} -> {t['no_refused_group_after']}",
              f"- sidecars accepted before and refused now: {len(t['lost_accepted'])}",
              f"- sidecars with a refused kind after that was not refused before: {len(t['worse_kinds'])}",
              f"- function steps accepted alone before and refused now: {len(t['fn_lost'])}",
              f"- function steps gained: {t['fn_gained']} {t['fn_gained_by_pass']}", '', '### Refused sidecars per kind',
              *[f"- {k['kind']}: {k['before']} -> {k['after']}" for k in t['kinds']], '',
              f"### Newly accepted sidecars ({len(t['newly_accepted'])})", *lst(t['newly_accepted'], n=200),
              f"### Newly refused sidecars ({len(t['lost_accepted'])})", *lst(t['lost_accepted'], n=200), '']
    if mc:
        L += ['## Machine-side stages', f"- before `{mc['before']}`, after `{mc['after']}`; {m.get('machine_before', '')} / {m.get('machine_after', '')}",
              f"- byte for byte identical: {'yes' if mc['identical'] else 'NO'}"]
        for f in mc['files']:
            if f['status'] != 'identical':
                L += [f"  - {f['file']}: {f['status']}", *[f'    {x}' for x in f.get('sample', [])]]
        L.append('')
    if ce:
        L += ['## Link-2 census', f"- before `{ce['before']}`, after `{ce['after']}`; {m.get('link2census_before', '')} / {m.get('link2census_after', '')}",
              f"- contracts {ce['contracts_before']} -> {ce['contracts_after']}; not read {len(ce['errors_before'])} -> {len(ce['errors_after'])}; mismatches {len(ce['mismatches_before'])} -> {len(ce['mismatches_after'])}"]
        names = {'plan': 'plans accepted', 'covered': 'plans covered', 'arm': 'arms accepted', 'init': 'inits accepted', 'check': 'whole checks true'}
        L += [f"- {names[k]}: {v['before']} -> {v['after']} of {v['of']} ({len(v['gained'])} gained, {len(v['lost'])} lost)" for k, v in ce['kinds'].items()]
        for p in parts_of(os.path.join(run, 'link2census-after'), 'test-'):
            L.append(f"- checker test {p[len('test-'):]}: {part_fault(os.path.join(run, 'link2census-after'), p) or 'passed'}")
        for k, v in ce['kinds'].items():
            if v['lost']:
                L += [f'### {names[k]}: lost', *lst(v['lost'], n=200)]
        for k in ('arm', 'init', 'check', 'plan'):
            if ce['kinds'][k]['gained']:
                L += [f'### {names[k]}: gained', *lst(ce['kinds'][k]['gained'])]
        L.append('')
    if ee:
        pc = ee['proofs']
        L += ['## End-to-end instances', f"- record `{os.path.join(run, 'e2e-after', 'e2e.json')}`; {m.get('e2e_after', '')}",
              f"- proofs `{pc['commit'][:12]}` (tree `{pc['tree'][:12]}`), Fe `{ee['compilers']['fe'][:12]}`, Sonatina `{ee['compilers']['sonatina'][:12]}`, {ee['flags']}; "
              f"{ee['seconds']} s, peak process {ee['peak_process_mb']} MB, peak scope {ee['peak_scope_mb']} MB"]
        for c in ee['contracts']:
            ax = sorted({a for x in c['theorems'].values() for a in x.get('axioms', [])})
            L.append(f"- {c['contract']}: {'holds' if c['ok'] else 'FAILS: ' + '; '.join(c['errors'])[:800]}; {c.get('init_bytes', '?')} B init, {c.get('runtime_bytes', '?')} B runtime, "
                     f"{c.get('modules', 0)} modules, {c['seconds']} s, axioms: {', '.join(ax) or '-'}")
        L.append('')
    times = [(k[len('time_'):], v) for k, v in m.items() if k.startswith('time_')]
    if times:
        L += ['## Timings (seconds)', *[f'- {k}: {v}' for k, v in times], '']
    L += ['## Files', f'- directory `{run}`; logs: land.log, build.log, audit.log; facts: meta.tsv, static.json, elab.json, table.json, machine.json, census.json, e2e-after/e2e.json']
    with open(os.path.join(run, 'REPORT.md'), 'w') as f:
        f.write('\n'.join(L) + '\n')
    v = {'name': m.get('name'), 'verdict': verdict, 'reasons': reasons, 'notes': notes, 'base': m.get('base'), 'base_tree': m.get('base_tree'),
         'tips': m['tips'], 'merge': m.get('merge'), 'tree': m.get('tree'), 'merge_branch': m.get('merge_branch'),
         'merge_pushed': m.get('merge_pushed', 'no'), 'push_requested': m.get('push_requested') == 'yes', 'pushed': m.get('pushed') == 'yes',
         'stages': [st for st, x in s.get('stages', {}).items() if x['selected']],
         'accepted_before': t['accepted_before'] if t else None, 'accepted_after': t['accepted_after'] if t else None,
         'link2': {k: [v['before'], v['after']] for k, v in ce['kinds'].items()} if ce else None,
         'e2e': {c['contract']: c['ok'] for c in ee['contracts']} if ee else None,
         'report': os.path.join(run, 'REPORT.md')}
    write_json(os.path.join(run, 'verdict.json'), v)
    if args.landings:
        row = [time.strftime('%Y-%m-%dT%H:%M:%S%z'), v['name'], (v['base'] or '-')[:12], (v['merge'] or '-')[:12], (v['tree'] or '-')[:12], verdict,
               'yes' if v['pushed'] else 'no', *(str(v[k]) if v[k] is not None else '-' for k in ('accepted_before', 'accepted_after'))]
        with open(args.landings, 'a') as f:
            fcntl.flock(f, fcntl.LOCK_EX)
            if f.tell() == 0:
                f.write('\t'.join(['time', 'name', 'base', 'sha', 'tree', 'verdict', 'pushed', 'accepted_before', 'accepted_after']) + '\n')
            f.write('\t'.join(row) + '\n')
    print(verdict)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest='cmd', required=True)
    p = sub.add_parser('static')
    p.add_argument('run'), p.add_argument('repo'), p.add_argument('base'), p.add_argument('merge')
    p.add_argument('--all-stages', action='store_true')
    p.set_defaults(fn=static)
    p = sub.add_parser('machine')
    p.add_argument('run'), p.add_argument('before'), p.add_argument('after')
    p.set_defaults(fn=machine)
    p = sub.add_parser('elab')
    p.add_argument('run'), p.add_argument('before'), p.add_argument('after')
    p.set_defaults(fn=elab)
    p = sub.add_parser('healthy')
    p.add_argument('kind', choices=STAGES), p.add_argument('dir'), p.add_argument('--names')
    p.set_defaults(fn=healthy)
    p = sub.add_parser('report')
    p.add_argument('run')
    p.add_argument('--dry', action='store_true')
    p.add_argument('--landings')
    p.set_defaults(fn=report)
    a = ap.parse_args()
    sys.exit(a.fn(a) or 0)


if __name__ == '__main__':
    main()
