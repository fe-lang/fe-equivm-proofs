#!/usr/bin/env python3
"""pt_compare.py [--json] BEFORE_DIR AFTER_DIR: the whole-corpus before/after table of two `scripts/PassTable.lean` runs (`*.out` files
with an `after` line per sidecar and a `fn` line per function step; `runpt.sh` writes them).  Prints the whole chain's accepted sidecars,
the sidecars with no refused place in the three groups, the sidecars refused per kind in a group, and the lists a landing must show:
sidecars accepted before and refused now, a refused kind after that was not refused before, function steps accepted alone before and
refused now (all three expected empty), the function steps gained per pass, and the sidecars newly accepted and newly refused by name.
With `--json` the same as one JSON object, plus the health of each run (parts, exit codes, stderr sizes, `ALLDONE`)."""
import argparse
import collections
import glob
import json
import os
import re
import sys


def load(d):
    rows, fn = {}, {}
    for f in sorted(glob.glob(d + '/*.out')):
        for line in open(f):
            p = line.rstrip('\n').split('\t')
            if p[0] == 'after':
                rows[p[1]] = p
            elif p[0] == 'fn':
                fn[(p[1], p[2], p[3], p[4], p[5], p[6])] = p[7]
    return rows, fn


def health(d):
    parts = []
    for f in sorted(glob.glob(d + '/*.out')):
        base = f[:-len('.out')]
        rc = open(base + '.rc').read().strip() if os.path.exists(base + '.rc') else 'missing'
        err = os.path.getsize(base + '.err') if os.path.exists(base + '.err') else -1
        parts.append({'part': os.path.basename(base), 'rc': rc, 'err_bytes': err})
    head = open(d + '/HEAD').read().strip() if os.path.exists(d + '/HEAD') else ''
    return {'dir': d, 'head': head, 'complete': os.path.exists(d + '/ALLDONE'), 'parts': parts}


def short(path):
    """The sidecar's name: below the corpus root, `top265-N/dir__name` as `top265/dir__name` and `top265v-N/dir__name` as
    `top265v/dir__name`, without the extension."""
    s = re.sub(r'^.*?/corpus-v\d+/', '', path)
    s = re.sub(r'^.*?/top265-\d+/', 'top265/', s)
    s = re.sub(r'^.*?/top265v-\d+/', 'top265v/', s)
    return s[:-len('.sidecar.json')] if s.endswith('.sidecar.json') else s


def kinds(p):
    return set() if p[2] == 'accepted' else {x.strip().split(':', 1)[1] for x in p[8].split(', ') if x.strip()}


def in_group(pl):
    return pl <= 5 or 19 <= pl <= 39 or 44 <= pl <= 65


def no_group_refusal(p):
    return p[2] == 'accepted' or not any(in_group(int(x.strip().split(':')[0])) for x in p[8].split(', ') if x.strip())


def kind_counts(rows):
    c = collections.Counter()
    for p in rows.values():
        if p[2] == 'accepted':
            continue
        ks = set()
        for x in [x.strip() for x in p[8].split(', ') if x.strip()]:
            if in_group(int(x.split(':')[0])):
                ks.add(x.split(':', 1)[1].split('/')[-1])
        c.update(ks)
    return c


def compare(bd, ad):
    b, bf = load(bd)
    a, af = load(ad)
    common = [s for s in b if s in a]
    cb, ca = kind_counts(b), kind_counts(a)
    worse = [(short(s), sorted(kinds(a[s]) - kinds(b[s]))) for s in common if kinds(a[s]) - kinds(b[s])]
    gained = [k for k in af if af[k] == 'true' and bf.get(k) != 'true']
    return {
        'sidecars_before': len(b), 'sidecars_after': len(a),
        'missing_after': sorted(short(s) for s in b if s not in a), 'missing_before': sorted(short(s) for s in a if s not in b),
        'accepted_before': sum(1 for p in b.values() if p[2] == 'accepted'),
        'accepted_after': sum(1 for p in a.values() if p[2] == 'accepted'),
        'no_refused_group_before': sum(1 for p in b.values() if no_group_refusal(p)),
        'no_refused_group_after': sum(1 for p in a.values() if no_group_refusal(p)),
        'kinds': [{'kind': k or '(none)', 'before': cb.get(k, 0), 'after': ca.get(k, 0)}
                  for k in sorted(set(cb) | set(ca), key=lambda k: (-cb.get(k, 0), k))],
        'lost_accepted': sorted(short(s) for s in common if b[s][2] == 'accepted' and a[s][2] != 'accepted'),
        'worse_kinds': worse,
        'fn_lost': sorted('\t'.join((short(k[0]),) + k[1:4]) for k in bf if bf[k] == 'true' and af.get(k) != 'true'),
        'fn_gained': len(gained), 'fn_gained_by_pass': dict(collections.Counter(k[3] for k in gained)),
        'newly_accepted': sorted(short(s) for s in common if b[s][2] != 'accepted' and a[s][2] == 'accepted'),
        'before': health(bd), 'after': health(ad),
    }


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n\n')[0])
    ap.add_argument('--json', action='store_true')
    ap.add_argument('before')
    ap.add_argument('after')
    args = ap.parse_args()
    r = compare(args.before, args.after)
    if args.json:
        json.dump(r, sys.stdout, indent=1)
        print()
        return
    print('sidecars', r['sidecars_before'], r['sidecars_after'])
    print('accepted by the whole chain: before', r['accepted_before'], 'after', r['accepted_after'])
    print('no refused place in the three groups: before', r['no_refused_group_before'], 'after', r['no_refused_group_after'])
    for k in r['kinds']:
        print(f"  {k['kind']:32s} before {k['before']:3d} after {k['after']:3d}")
    print('sidecars accepted before and refused now:', len(r['lost_accepted']))
    print('sidecars with a refused kind after that was not refused before:', len(r['worse_kinds']), r['worse_kinds'][:5])
    print('function steps accepted alone before and refused now:', len(r['fn_lost']))
    print('function steps accepted alone now and not before:', r['fn_gained'], r['fn_gained_by_pass'])
    print('whole-chain newly accepted sidecars:', len(r['newly_accepted']))
    for s in r['newly_accepted']:
        print('  newly accepted', s)
    for s in r['lost_accepted']:
        print('  newly refused', s)
    for s in r['missing_after']:
        print('  missing after', s)
    for s in r['missing_before']:
        print('  missing before', s)


if __name__ == '__main__':
    main()
