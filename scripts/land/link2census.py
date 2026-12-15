#!/usr/bin/env python3
"""link2census.py: the link-2 census of a landing (runlink2census.sh, check.py).

  link2census.py parts N ROOT…             print N lines: the directories below the ROOTs that hold lowering records
                                            (`*.link2.json`), shared out by size, each line one run of scripts/Link2Census.lean
  link2census.py compare [--json] A B      compare two stage outputs (A: the base's, B: the merge's)

What counts as lost, each by the record's path and the symbol or arm:
  plan    a body plan `checkFn` accepted and now does not (refused, unread, or gone); an entry plan read and now not
  covered a body plan whose whole closure was accepted and now is not
  arm     a runtime arm accepted and now not
  init    a constructor accepted and now not
  check   `Link2.check` true, with nothing left out or with the refused arms left out, and now false"""
import argparse
import json
import os
import sys

KINDS = ('plan', 'covered', 'arm', 'init', 'check')


def parts(n, roots):
    dirs = {}
    for root in roots:
        if not os.path.isdir(root):
            sys.exit(f'link2census: no corpus directory {root}')
        found = [(d, sum(os.path.getsize(os.path.join(d, f)) for f in fs if f.endswith('.link2.json')))
                 for d, _, fs in os.walk(root) if any(f.endswith('.link2.json') for f in fs)]
        if not found:
            sys.exit(f'link2census: no *.link2.json below {root}')
        # The census walks a directory to the bottom: one inside another would be counted twice.
        for d, size in sorted(found):
            up = next((e for e in dirs if d.startswith(e + '/')), None)
            dirs[up or d] = dirs.get(up or d, 0) + size
    bins = [[0, []] for _ in range(n)]
    for d, size in sorted(dirs.items(), key=lambda x: (-x[1], x[0])):
        b = min(bins, key=lambda x: x[0])
        b[0] += size
        b[1].append(d)
    for _, ds in bins:
        if any(' ' in d for d in ds):
            sys.exit('link2census: a corpus path has a space')
        if ds:
            print(' '.join(ds))


def load(d):
    """The verdicts of one stage output: {kind: {key: accepted}}, and its counts."""
    r = {k: {} for k in KINDS}
    c = {'contracts': 0, 'errors': [], 'mismatches': []}
    why = {}
    for f in sorted(os.listdir(d)):
        if not (f.startswith('census-') and f.endswith('.out')):
            continue
        for line in open(os.path.join(d, f), encoding='utf-8'):
            p = line.rstrip('\n').split('\t')
            if p[0] in ('plan', 'arm', 'init', 'check', 'error') and len(p) < 3:
                sys.exit(f'link2census: cannot read a line of {d}/{f}: {line[:200]!r}')
            if p[0] == 'plan':
                key, n = f'{p[1]} {p[2]}', 1
                while key in r['plan']:
                    n += 1
                    key = f'{p[1]} {p[2]} #{n}'
                body = p[3] == 'body'
                r['plan'][key] = p[4] == 'read' and (not body or p[6] == 'true')
                if body:
                    r['covered'][key] = p[4] == 'read' and p[-1] == 'true'
                why[key] = p[7] if p[4] == 'read' else 'unread: ' + p[5]
            elif p[0] == 'arm':
                key = f'{p[1]} arm {p[2]} {p[3]}'
                r['arm'][key], why[key] = p[4] == 'true', p[5]
            elif p[0] == 'init':
                key = f'{p[1]} init'
                r['init'][key], why[key] = p[2] == 'true', p[3] if len(p) > 3 else ''
            elif p[0] == 'check':
                c['contracts'] += 1
                r['check'][f'{p[1]} check, nothing left out'] = p[2] == 'true'
                r['check'][f'{p[1]} check, refused arms left out'] = p[3] == 'true'
            elif p[0] == 'error':
                c['errors'].append(f'{p[1]}: {p[2]}')
            elif p[0].lower().endswith('mismatch'):
                c['mismatches'].append(' '.join(p[1:4]))
    try:
        c['roots'] = open(os.path.join(d, 'ROOTS')).read()
    except OSError:
        c['roots'] = ''
    return r, c, why


def compare(a, b):
    ra, ca, _ = load(a)
    rb, cb, why = load(b)
    common = os.path.commonpath([k.split(' ')[0] for k in ra['init']] or ['/']) + '/'
    short = lambda s: s.replace(common, '').replace('.link2.json', '')
    res = {'before': a, 'after': b, 'kinds': {}, 'same_roots': ca['roots'] == cb['roots'],
           **{f'{k}_{s}': c[k] if k == 'contracts' else [short(x) for x in c[k]]
              for s, c in (('before', ca), ('after', cb)) for k in ('contracts', 'errors', 'mismatches')}}
    for k in KINDS:
        lost = sorted(x for x, ok in ra[k].items() if ok and not rb[k].get(x))
        gained = sorted(x for x, ok in rb[k].items() if ok and not ra[k].get(x))
        res['kinds'][k] = {'of': len(rb[k]), 'before': sum(ra[k].values()), 'after': sum(rb[k].values()),
                           'lost': [short(x) + (f' ({why[x][:160]})' if why.get(x) else '' if x in rb[k] else ' (no such line now)') for x in lost],
                           'gained': [short(x) for x in gained]}
    return res


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest='cmd', required=True)
    p = sub.add_parser('parts')
    p.add_argument('n', type=int), p.add_argument('roots', nargs='+')
    p = sub.add_parser('compare')
    p.add_argument('--json', action='store_true'), p.add_argument('before'), p.add_argument('after')
    a = ap.parse_args()
    if a.cmd == 'parts':
        return parts(a.n, a.roots)
    r = compare(a.before, a.after)
    if a.json:
        json.dump(r, sys.stdout, indent=1)
        print()
        return
    print(f"contracts {r['contracts_before']} -> {r['contracts_after']}, not read {len(r['errors_before'])} -> {len(r['errors_after'])}, "
          f"mismatches {len(r['mismatches_before'])} -> {len(r['mismatches_after'])}")
    for k, v in r['kinds'].items():
        print(f"{k}: {v['before']} -> {v['after']} of {v['of']}; {len(v['lost'])} lost, {len(v['gained'])} gained")
        for x in v['lost']:
            print(f'  LOST {x}')


if __name__ == '__main__':
    main()
