#!/usr/bin/env python3
"""stmts.py [--json] [--repo DIR] [--name N]... REV_A REV_B   (or  A..B)

Compare the statements of the audited declarations between two git revisions, without a checkout.

The audited names are those of `scripts/expected/audit.txt` at either revision (plus any `--name`).  Each
is a FULL name, so the declaration is found by the namespaces around it: `theorem foo` inside
`namespace A` / `namespace B` is `A.B.foo`; the same short name in another namespace or file is another
declaration.  The statement of a declaration is its text from the keyword
(`theorem|lemma|def|abbrev|instance|structure|class|inductive|axiom|opaque`) to the `:=`, `where` or `|`
that begins its body at nesting depth 0, with comments dropped and whitespace collapsed; the proof is never
compared.  A `structure`, `class` or `inductive` is compared whole (its fields and constructors are its
definition).  A `def`, `abbrev`, `instance` or `opaque` also has a body, compared separately and reported
as `body_changed` (information: its statement is the header only).

Status per name: unchanged, changed (old and new text), added (declared at B, audited only at B),
removed (declared at A, gone at B and no longer audited), not_found (no declaration found at one or both
revisions).  `hold` lists the names a landing must not take silently: changed and removed.  A not_found name is
neither: a command may generate the declaration, so only a built environment can tell.  `undecided` lists those audited at
A, and the caller must compare them by their elaborated statements (land.sh: the stage `elab`) or hold.
Exit status 0, whatever the result; the callers read `hold` and `undecided`.
"""
import argparse
import bisect
import json
import re
import subprocess
import sys

AUDIT_FILE = 'scripts/expected/audit.txt'
KEYWORDS = 'theorem|lemma|def|abbrev|instance|structure|inductive|class|axiom|opaque'
MODS = r'(?:(?:private|protected|noncomputable|partial|unsafe|nonrec|public|meta)[ \t]+)*'
DECL_RE = re.compile(r'^(?:@\[[^\n]*?\][ \t]*)*' + MODS + r'(' + KEYWORDS + r')\b[ \t]*', re.M)
EVENT_RE = re.compile(r'^(?:(?:noncomputable|public|private|meta)[ \t]+)*(namespace|section|end|mutual)\b[ \t]*([^\n]*)', re.M)
COMMAND_RE = re.compile(
    r'^(?:@\[|(?:' + KEYWORDS + r'|private|protected|noncomputable|partial|unsafe|nonrec|public|meta|example|namespace|section|end|'
    r'open|variable|universe|set_option|attribute|mutual|macro|macro_rules|syntax|elab|elab_rules|notation|infix|infixl|infixr|'
    r'prefix|postfix|declare_syntax_cat|deriving|export|import|initialize|builtin_initialize|local|scoped|run_cmd|add_decl_doc|'
    r'compile_inductive|simproc|grind_pattern|register_simp_attr)\b|#[a-z_]+\b)', re.M)
LEX_RE = re.compile(r"/-|--|\"|'")
BLOCK_RE = re.compile(r'/-|-/')
STRING_RE = re.compile(r'"(?:\\.|[^"\\])*"', re.S)
CHAR_RE = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u\{[0-9a-fA-F]+\}|.)|[^\\'\n])'")
TOKEN_RE = re.compile(r'[(\[{⟨⦃]|[)\]}⟩⦄]|:=|\bwhere\b|(?<![|<])\|(?![|>|])')
NAME_RE = re.compile(r'(?:\(priority[^)]*\)[ \t\n]*)?([^\s(){}\[\]⟨⟩:,@]+)')
OPEN, CLOSE = '([{⟨⦃', ')]}⟩⦄'
WHOLE = ('structure', 'inductive', 'class')


def blank(s):
    return re.sub(r'[^\n]', ' ', s)


def lex(t):
    """(clean, mask) of the same length as t: comments blanked in both, string and character literals kept in
    `clean` and filled with `S` in `mask`."""
    clean, mask, i, n = [], [], 0, len(t)
    while i < n:
        m = LEX_RE.search(t, i)
        if not m:
            clean.append(t[i:])
            mask.append(t[i:])
            break
        j = m.start()
        clean.append(t[i:j])
        mask.append(t[i:j])
        s = m.group()
        i = j + 1
        if s == '--':
            e = t.find('\n', j)
            e = n if e < 0 else e
            clean.append(' ' * (e - j))
            mask.append(' ' * (e - j))
            i = e
        elif s == '/-':
            depth, k = 1, j + 2
            while depth and k < n:
                m2 = BLOCK_RE.search(t, k)
                if not m2:
                    k = n
                    break
                depth += 1 if m2.group() == '/-' else -1
                k = m2.end()
            clean.append(blank(t[j:k]))
            mask.append(blank(t[j:k]))
            i = k
        else:
            m2 = STRING_RE.match(t, j) if s == '"' else (CHAR_RE.match(t, j) if j == 0 or not (t[j - 1].isalnum() or t[j - 1] in "_'") else None)
            if m2:
                lit = m2.group()
                clean.append(lit)
                mask.append(lit[0] + re.sub(r'[^\n]', 'S', lit[1:-1]) + lit[-1])
                i = m2.end()
            else:
                clean.append(s)
                mask.append(s)
    return ''.join(clean), ''.join(mask)


def norm(s):
    return ' '.join(s.split())


def parse(text):
    """The declarations of one Lean file: [(full name, kind, line, statement, body or None)]."""
    clean, mask = lex(text)
    events = [(m.start(), 'ev', m) for m in EVENT_RE.finditer(mask)] + [(m.start(), 'decl', m) for m in DECL_RE.finditer(mask)]
    events.sort(key=lambda e: e[0])
    commands = [m.start() for m in COMMAND_RE.finditer(mask)]
    stack = []  # (kind, name, namespace components)
    out = []
    for _, what, m in events:
        if what == 'ev':
            kind, rest = m.group(1), m.group(2).strip()
            if kind == 'namespace':
                stack.append(('namespace', rest, [c for c in rest.split('.') if c]))
            elif kind in ('section', 'mutual'):
                stack.append((kind, rest, []))
            else:
                at = next((i for i in reversed(range(len(stack))) if stack[i][1] == rest and stack[i][0] != 'mutual'), None) if rest else None
                del stack[len(stack) - 1 if at is None else at:]
            continue
        kind = m.group(1)
        nm = NAME_RE.match(mask, m.end())
        if not nm or re.search(r'\bprivate\b', m.group(0)[:m.start(1) - m.start()]):
            continue
        name = nm.group(1)
        if name.startswith('_root_.'):
            full = name[len('_root_.'):]
        else:
            full = '.'.join([c for k, _, cs in stack if k == 'namespace' for c in cs] + [name])
        # end of the declaration: the next command start after the keyword
        at = bisect.bisect_right(commands, m.end())
        k = commands[at] if at < len(commands) else len(mask)
        if kind in WHOLE:
            out.append((full, kind, text.count('\n', 0, m.start(1)) + 1, norm(clean[m.start(1):k]), None))
            continue
        depth, end, sep = 0, k, None
        for t in TOKEN_RE.finditer(mask, nm.end(), k):
            g = t.group()
            if g in OPEN:
                depth += 1
            elif g in CLOSE:
                depth = max(0, depth - 1)
            elif depth == 0:
                end, sep = t.start(), g
                break
        stmt = norm(clean[m.start(1):end])
        body = norm(clean[end:k]) if sep is not None and kind != 'theorem' and kind != 'lemma' else None
        out.append((full, kind, text.count('\n', 0, m.start(1)) + 1, stmt, body))
    return out


def git(repo, *args, data=None):
    return subprocess.run(['git', '-C', repo, *args], input=data, capture_output=True, check=True).stdout


def sources(repo, rev, scripts=False):
    """{path: blob sha} of the Lean sources outside scripts/ (or with them) at rev."""
    out = {}
    for rec in git(repo, 'ls-tree', '-r', '-z', rev).split(b'\0'):
        if not rec:
            continue
        meta, path = rec.split(b'\t', 1)
        path = path.decode()
        if path.endswith('.lean') and not path.startswith('.lake/') and (scripts or not path.startswith('scripts/')):
            out[path] = meta.split()[2].decode()
    return out


def blobs(repo, shas):
    """{sha: text} through one `git cat-file --batch`."""
    shas = sorted(shas)
    if not shas:
        return {}
    raw = git(repo, 'cat-file', '--batch', data=('\n'.join(shas) + '\n').encode())
    out, i = {}, 0
    for sha in shas:
        j = raw.index(b'\n', i)
        _, _, size = raw[i:j].split()
        out[sha] = raw[j + 1:j + 1 + int(size)].decode('utf-8', 'replace')
        i = j + 1 + int(size) + 1
    return out


def audit_names(repo, rev):
    try:
        text = git(repo, 'show', f'{rev}:{AUDIT_FILE}').decode()
    except subprocess.CalledProcessError:
        return set()
    return {m.group(1) for m in re.finditer(r'^(\S+): \[', text, re.M)}


def index(repo, rev, cache):
    """{full name: [(file, line, kind, statement, body)]} of the declarations at rev; parses each blob once."""
    files = sources(repo, rev)
    todo = {sha for sha in files.values() if sha not in cache}
    for sha, text in blobs(repo, todo).items():
        cache[sha] = parse(text)
    idx = {}
    for path, sha in files.items():
        for full, kind, line, stmt, body in cache[sha]:
            idx.setdefault(full, []).append((path, line, kind, stmt, body))
    return idx


def compare(repo, rev_a, rev_b, extra=()):
    audit_a, audit_b = audit_names(repo, rev_a), audit_names(repo, rev_b)
    names = sorted(audit_a | audit_b | set(extra))
    cache = {}
    ia, ib = index(repo, rev_a, cache), index(repo, rev_b, cache)
    res = {'rev_a': rev_a, 'rev_b': rev_b, 'names': len(names), 'unchanged': [], 'changed': [], 'added': [], 'removed': [],
           'not_found': [], 'body_changed': [], 'hold': [], 'undecided': []}

    def show(d):
        return [{'file': f, 'line': ln, 'kind': k, 'text': s} for f, ln, k, s, _ in d]

    for n in names:
        da, db = ia.get(n), ib.get(n)
        if da and db:
            if sorted(x[3] for x in da) == sorted(x[3] for x in db):
                res['unchanged'].append(n)
                if sorted(x[4] or '' for x in da) != sorted(x[4] or '' for x in db):
                    res['body_changed'].append(n)
            else:
                res['changed'].append({'name': n, 'old': show(da), 'new': show(db)})
                res['hold'].append(f'changed: {n}')
        elif db and not da and n not in audit_a:
            res['added'].append({'name': n, 'new': show(db)})
        elif da and not db and n not in audit_b:
            res['removed'].append({'name': n, 'old': show(da)})
            res['hold'].append(f'removed: {n}')
        else:
            where = ('A' if not da else '') + ('B' if not db else '')
            res['not_found'].append({'name': n, 'missing_at': where, 'audited_at_a': n in audit_a})
            if n in audit_a:
                res['undecided'].append(n)
    return res


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n\n')[0])
    ap.add_argument('--json', action='store_true')
    ap.add_argument('--repo', default='.')
    ap.add_argument('--name', action='append', default=[])
    ap.add_argument('revs', nargs='+')
    a = ap.parse_args()
    revs = a.revs[0].split('..') if len(a.revs) == 1 and '..' in a.revs[0] else a.revs
    if len(revs) != 2:
        sys.exit('usage: stmts.py [--json] [--repo DIR] REV_A REV_B')
    r = compare(a.repo, revs[0], revs[1], a.name)
    if a.json:
        json.dump(r, sys.stdout, indent=1)
        print()
        return
    print(f"{r['names']} audited names, {revs[0]} -> {revs[1]}: {len(r['unchanged'])} unchanged, {len(r['changed'])} changed, "
          f"{len(r['added'])} added, {len(r['removed'])} removed, {len(r['not_found'])} not found; "
          f"{len(r['body_changed'])} with a changed body")
    for c in r['changed']:
        print(f"CHANGED {c['name']}")
        for tag, ds in (('old', c['old']), ('new', c['new'])):
            for d in ds:
                print(f"  {tag} {d['file']}:{d['line']}: {d['text']}")
    for c in r['removed']:
        print(f"REMOVED {c['name']}")
    for c in r['added']:
        print(f"ADDED {c['name']}: {c['new'][0]['file']}:{c['new'][0]['line']}")
    for c in r['not_found']:
        print(f"NOT FOUND {c['name']} (missing at {c['missing_at']}, audited at A: {c['audited_at_a']})")
    for n in r['body_changed']:
        print(f"BODY CHANGED {n}")


if __name__ == '__main__':
    main()
