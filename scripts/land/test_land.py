#!/usr/bin/env python3
"""python3 scripts/land/test_land.py: the landing tools' decisions on small made-up inputs; no Lean, no build, a few seconds."""
import argparse
import contextlib
import io
import json
import os
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.dont_write_bytecode = True
STATE = tempfile.TemporaryDirectory()
CONFIG = subprocess.run(['bash', '-c', f'. "{HERE}/config.sh" && env -0'], capture_output=True, text=True,
                        env={**os.environ, 'LAND_STATE': STATE.name}).stdout
os.environ.update(kv.split('=', 1) for kv in CONFIG.split('\0') if kv.startswith('LAND_'))
import check  # noqa: E402
import landlib  # noqa: E402
import link2census  # noqa: E402

GEN = 'A.Gen.made_check'  # what a command generates: no source line declares it


def write(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'w') as f:
        f.write(text)


class Land(unittest.TestCase):
    def setUp(self):
        t = tempfile.TemporaryDirectory()
        self.addCleanup(t.cleanup)
        self.dir = t.name
        self.repo, self.run_ = os.path.join(t.name, 'repo'), os.path.join(t.name, 'run')
        os.makedirs(self.repo), os.makedirs(self.run_)
        self.git('init', '-q')
        self.base = self.commit({'Fe/A.lean': 'namespace A\ntheorem plain : True := trivial\nend A\n', 'Fe/Sonatina/Link2/Check.lean': 'import Fe.Deep\n',
                                 'Fe/Deep.lean': '-- d\n', 'Fe/Other.lean': '-- o\n', 'docs.md': 'x\n',
                                 'scripts/Link2Census.lean': '/- c -/\nimport Fe.Sonatina.Link2.Check\nimport Lean\n',
                                 'scripts/expected/audit.txt': self.audit('A.plain', GEN)})

    def git(self, *a):
        return subprocess.run(['git', '-C', self.repo, '-c', 'user.name=t', '-c', 'user.email=t@t', *a], check=True, capture_output=True, text=True).stdout.strip()

    def commit(self, files):
        for p, text in files.items():
            write(os.path.join(self.repo, p), text)
        self.git('add', '-A')
        self.git('commit', '-qm', 'c')
        return self.git('rev-parse', 'HEAD')

    @staticmethod
    def audit(*names):
        return ''.join(f'{n}: [propext] + 0 native_decide\n' for n in names)

    def static(self, merge):
        with contextlib.redirect_stdout(io.StringIO()) as o:
            check.static(argparse.Namespace(run=self.run_, repo=self.repo, base=self.base, merge=merge, all_stages=False))
        stages = o.getvalue().split("stages='")[1].split("'")[0].split()
        return check.read_json(os.path.join(self.run_, 'static.json')), stages

    def elab(self, side, rows):
        """A run of the stage elab with one line per (name, rest)."""
        d = os.path.join(self.run_, 'elab-' + side)
        names = open(os.path.join(self.run_, 'elab-names')).read()
        write(d + '/NAMES', names)
        have = {n.lstrip('!'): 'theorem\tM\tt0\t-\t0\tT' for n in names.split()} | rows
        write(d + '/elab.out', ''.join(f'{n}\t{r}\n' for n, r in have.items()))
        write(d + '/elab.rc', 'rc=0\n'), write(d + '/elab.err', ''), write(d + '/EDONE', '')
        return d

    def verdict(self, merge, before, after, extra=''):
        """The verdict on a landing that built and passed the audit, the stage elab having printed these lines."""
        s, _ = self.static(merge)
        b, a = self.elab('before', before), self.elab('after', after)
        for d in (b, a):
            self.assertEqual(check.healthy(argparse.Namespace(kind='elab', dir=d, names=os.path.join(self.run_, 'elab-names'))), 0)
        check.elab(argparse.Namespace(run=self.run_, before=b, after=a))
        write(self.run_ + '/meta.tsv', f'build\tran\nbuild_rc\t0\naudit_rc\t0\nbase\t{self.base}\nmerge\t{merge}\n{extra}')
        for st, v in s['stages'].items():
            v['selected'] = st == 'elab'
        check.write_json(self.run_ + '/static.json', s)
        return check.verdict_of(self.run_)

    def test_generated_name(self):
        merge = self.commit({'docs.md': 'y\n'})
        s, stages = self.static(merge)
        self.assertEqual((s['reasons'], stages, s['stmts']['undecided']), ([], ['elab'], [GEN]))
        self.assertIn('!' + GEN, open(self.run_ + '/elab-names').read().split())
        row = 'theorem\tM\tt1\tg1\t3\tmade = true'
        self.assertEqual(self.verdict(merge, {GEN: row}, {GEN: row}), ('CLEAN', [], []))

    def test_generated_name_missing_or_changed_holds(self):
        merge = self.commit({'docs.md': 'y\n'})
        row = 'theorem\tM\tt1\tg1\t3\tmade = true'
        for before, after, want in ((row, 'missing', 'missing'), ('missing', 'missing', 'missing at the base too'), ('missing', row, 'missing at the base'),
                                    (row, row.replace('t1', 't2'), 'changed'), (row, row.replace('g1', 'g2'), 'definitions generated with it differ'),
                                    (row, row.replace('theorem', 'axiom'), 'a theorem before, a axiom now')):
            v, reasons, _ = self.verdict(merge, {GEN: before}, {GEN: after})
            self.assertEqual((v, len(reasons)), ('HOLD', 1), (before, after, reasons))
            self.assertIn(GEN, reasons[0]), self.assertIn(want, reasons[0])

    def test_name_gone_from_the_sources_is_looked_up(self):
        merge = self.commit({'Fe/A.lean': '-- empty\n'})
        row = 'theorem\tM\tt1\tg1\t3\tx'
        v, reasons, _ = self.verdict(merge, {GEN: row, 'A.plain': row}, {GEN: row, 'A.plain': 'missing'})
        self.assertEqual((v, len(reasons)), ('HOLD', 1)), self.assertIn('A.plain missing', reasons[0])

    def test_elab_did_not_run_holds(self):
        merge = self.commit({'docs.md': 'y\n'})
        self.static(merge)
        write(self.run_ + '/meta.tsv', 'build\tran\nbuild_rc\t0\naudit_rc\t0\n')
        self.assertEqual(check.verdict_of(self.run_)[0], 'HOLD')
        write(self.run_ + '/meta.tsv', 'build\tskipped\nstatic_only\tyes\n')
        v, _, notes = check.verdict_of(self.run_)
        self.assertEqual(v, 'PREVIEW'), self.assertTrue(any(GEN in n for n in notes))

    def test_drift_is_a_note(self):
        merge = self.commit({'docs.md': 'y\n'})
        row = 'theorem\tM\tt1\tg1\t3\tx'
        v, _, notes = self.verdict(merge, {GEN: row}, {GEN: row, 'A.plain': 'theorem\tM\tt9\t-\t0\tT'})
        self.assertEqual(v, 'CLEAN'), self.assertIn('A.plain', notes[0])

    def test_stage_selection(self):
        for files, want in (({'Fe/Deep.lean': '-- e\n'}, ['elab', 'link2census', 'e2e']), ({'Fe/Other.lean': '-- e\n'}, ['elab', 'e2e']),
                            ({'scripts/XCheckTest.lean': '-- e\n'}, ['elab', 'link2census']), ({'scripts/GenInstance.lean': '-- e\n'}, ['elab', 'e2e'])):
            merge = self.commit(files)
            self.assertEqual(self.static(merge)[1], want, files)
            self.git('reset', '-q', '--hard', self.base)

    def census(self, side, lines, tests={'T': 0}):
        d = os.path.join(self.run_, 'link2census-' + side)
        write(d + '/ROOTS', '/c/a/A.link2.json 1\n'), write(d + '/LDONE', '')
        write(d + '/census-0.out', ''.join('\t'.join(x) + '\n' for x in lines))
        for p, rc in {'census-0': 0, **{'test-' + t: rc for t, rc in tests.items()}}.items():
            write(f'{d}/{p}.rc', f'rc={rc}\n'), write(f'{d}/{p}.err', '')
            if p != 'census-0':
                write(f'{d}/{p}.out', '')
        return d

    def census_verdict(self, before, after, tests={'T': 0}):
        b, a = self.census('before', before), self.census('after', after, tests)
        check.write_json(self.run_ + '/census.json', link2census.compare(b, a))
        return check.census_reasons(self.run_)

    def test_census(self):
        F = '/c/a/A.link2.json'
        plan = lambda s, ok, cov, why='': ['plan', F, s, 'body', 'read', 'word', ok, why, '', '', '', cov]
        rest = [['init', F, 'true', ''], ['check', F, 'false', 'true', '1']]
        arm = lambda ok: ['arm', F, '0', 'recv', ok, '', '1', '0', '0', '', 'f']
        base = [plan('f', 'true', 'true'), plan('g', 'false', 'false', 'entry'), arm('true'), *rest]
        self.assertEqual(self.census_verdict(base, base), [])
        self.assertEqual(self.census_verdict(base, [base[0], plan('g', 'true', 'true'), *base[2:]]), [])
        gained = check.read_json(self.run_ + '/census.json')['kinds']['plan']['gained']
        self.assertEqual(len(gained), 1)
        for after, want in (([plan('f', 'false', 'false', 'entry'), *base[1:]], 'plans accepted before and refused now: 1'),
                            ([plan('f', 'true', 'false'), *base[1:]], 'plans covered before and not now: 1'), (base[1:], 'plans accepted before'),
                            ([['plan', F, 'f', 'body', 'unread', 'class', '-', '', '', ''], *base[1:]], 'plans accepted before'),
                            ([*base[:2], arm('false'), *rest], 'arms accepted before and refused now: 1'),
                            ([*base[:3], ['init', F, 'false', 'x'], rest[1]], 'inits accepted before and refused now: 1'),
                            ([*base[:4], ['check', F, 'false', 'false', '1']], 'whole checks true before and false now: 1'),
                            ([*base, ['mismatch', F, 'f', 'true', 'none']], 'mirror disagrees'), ([['error', F, 'spec ir: x']], 'contracts not read')):
            self.assertTrue(any(want in r for r in self.census_verdict(base, after)), (want, self.census_verdict(base, after)))
        self.assertTrue(any('test T failed: rc=1' in r for r in self.census_verdict(base, base, {'T': 1})))
        os.unlink(self.run_ + '/link2census-after/test-T.out')
        self.assertTrue(any('test T is gone' in r for r in check.census_reasons(self.run_)))

    def test_census_parts(self):
        for p, n in (('x/A', 5), ('x/A/sub', 1), ('x/B', 9), ('y/C', 3)):
            write(os.path.join(self.dir, p, 'c.link2.json'), 'x' * n)
        with contextlib.redirect_stdout(io.StringIO()) as o:
            link2census.parts(2, [self.dir + '/x', self.dir + '/y'])
        got = [[os.path.relpath(d, self.dir) for d in line.split()] for line in o.getvalue().splitlines()]
        self.assertEqual(got, [['x/B'], ['x/A', 'y/C']])
        with self.assertRaises(SystemExit):
            link2census.parts(2, [self.dir + '/none'])

    def test_e2e(self):
        write(self.run_ + '/meta.tsv', 'tree\tTREE\n')
        self.assertIn('no record', check.e2e_reasons(self.run_)[0])
        rec = {'ok': True, 'errors': [], 'proofs': {'tree': 'TREE'}, 'contracts': [{'contract': 'C', 'ok': True, 'errors': []}]}
        path = self.run_ + '/e2e-after/e2e.json'
        write(path, json.dumps(rec))
        self.assertEqual(check.e2e_reasons(self.run_), [])
        write(path, json.dumps({**rec, 'proofs': {'tree': 'ANOTHER'}}))
        self.assertIn("not the merge's", check.e2e_reasons(self.run_)[0])
        write(path, json.dumps({**rec, 'ok': False, 'contracts': [{'contract': 'C', 'ok': False, 'errors': ['no such theorem']}]}))
        self.assertIn('no such theorem', check.e2e_reasons(self.run_)[0])

    def test_imports(self):
        self.assertEqual(landlib.header_imports('/- import X /- n -/ -/\nmodule\n-- import Y\npublic import A.B -- c\nimport C\n\n/-! d -/\nopen C\nimport D\n'), ['A.B', 'C'])


if __name__ == '__main__':
    unittest.main(warnings='ignore')
