#!/usr/bin/env python3
"""e2e.py WORKTREE OUTDIR: the end-to-end instances of the list LAND_E2E_LIST (e2e.json) on the built WORKTREE.

The worktree must be built at its tree.  For each contract of the list: check the sha256 of every input against the
list; generate the instance from the inputs with the worktree's own `scripts/GenInstance.lean` (mode `e2e`); compile every generated module with `lean`, against the
worktree's own compiled files (`landlib.overlay`); then ask the environment (`e2e_audit.lean`) for the theorems
`THEOREMS` below.  The contract holds when every generated module compiles, each of them is a theorem, and
their axioms are among propext, Classical.choice and Quot.sound.  Of the generator it uses the command line and those names
only: the modules are the `.lean` files it writes, their order is their imports'.

Writes OUTDIR/e2e.json, the record (what was proved, from which inputs, on which tree, at what cost), OUTDIR/e2e.log, and
OUTDIR/EDONE.  Exit status 0 when every contract holds.  The generated files are deleted, except the sources of a contract
that fails (OUTDIR/failed/).  Run it under the heavy lock and the memory ceiling, with nothing building in the worktree."""
import hashlib
import json
import os
import shutil
import signal
import subprocess
import sys
import threading
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import landlib  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
# The end theorems, the deployed contract in one statement, the checks of the program itself, and the end theorems without the
# excuse for running out of gas or of stack: a contract of the list must have all of them.
THEOREMS = ('deploy_refines_fe', 'runtime_refines_fe', 'deployed_refines_fe', 'created_refines_fe', 'program_ok', 'selectors_ok',
            'spec_check', 'runtime_ends_fe', 'deploy_ends_fe')
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
# The generator's arguments, in order, and the files they are: C is the contract's name.
INPUTS = (('sidecar', '{C}.sidecar.json'), ('init_bin', '{C}.bin'), ('runtime_bin', '{C}.runtime.bin'), ('link2', '{C}.link2.json'),
          ('spec_ir', '{C}.spec-ir.json'), ('library', 'spec-ir.library.json'))


def sha256(path):
    with open(path, 'rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def git(w, *args):
    return landlib.out(['git', *args], w).strip()


def run(cmd, cwd, env, log, timeout):
    """(status, seconds, peak MB of the process, output); the status is an exit code or the reason it was stopped."""
    t = time.monotonic()
    with open(log, 'w+b') as f:
        p = subprocess.Popen(cmd, cwd=cwd, env=env, stdin=subprocess.DEVNULL, stdout=f, stderr=subprocess.STDOUT, start_new_session=True)
        late = []
        timer = threading.Timer(timeout, lambda: (late.append(1), os.killpg(p.pid, signal.SIGKILL)))
        timer.start()
        _, status, usage = os.wait4(p.pid, 0)
        timer.cancel()
        p.returncode = rc = os.waitstatus_to_exitcode(status)
        f.seek(0)
        text = f.read().decode('utf-8', 'replace')
    if late:
        rc = f'timeout after {timeout} s'
    elif rc < 0:
        rc = f'killed by {signal.Signals(-rc).name}' + (' (memory ceiling?)' if rc == -signal.SIGKILL else '')
    return rc, time.monotonic() - t, usage.ru_maxrss / 1024, text


def scope_peak():
    """The peak memory of this run's systemd scope in MB (file cache included), if it has one of its own."""
    try:
        path = next(line.split(':', 2)[2].strip() for line in open('/proc/self/cgroup') if line.startswith('0::'))
        if path.endswith('.scope') and '/run-' in path:
            return round(int(open(f'/sys/fs/cgroup{path}/memory.peak').read()) / 2**20)
    except (OSError, StopIteration, ValueError):
        pass
    return None


class Failed(Exception):
    pass


def compile_all(mods, root, lean, env, jobs, timeout, say):
    """Compile every module of `mods` ({module: source}) in import order, at most `jobs` at a time."""
    deps = {}
    for m, src in mods.items():
        with open(src, encoding='utf-8') as f:
            text = f.read()
        if 'skipKernelTC' in text:
            raise Failed(f'module {m} turns the kernel check off')
        deps[m] = {d for d in landlib.header_imports(text) if d.split('.')[0] == m.split('.')[0]}
        if deps[m] - mods.keys():
            raise Failed(f'module {m} imports {sorted(deps[m] - mods.keys())}, which the generator did not write')
    sinks = sorted(mods.keys() - set().union(*deps.values()))
    todo, done, running, failed, stats = set(mods), set(), set(), [], []
    cond = threading.Condition()

    def one(m):
        src = mods[m]
        rc, s, mb, text = run([lean, '-R', root, '-o', src[:-len('.lean')] + '.olean', src], root, env, src + '.log', timeout)
        with cond:
            running.discard(m)
            stats.append({'module': m, 'seconds': round(s, 1), 'peak_mb': round(mb)})
            if rc == 0:
                done.add(m)
            else:
                failed.append(f'module {m}: {rc}: {" ".join(text.split())[:600]}')
            cond.notify()

    with cond:
        while todo or running:
            ready = sorted((m for m in todo if deps[m] <= done), key=lambda m: -os.path.getsize(mods[m]))
            if failed:
                todo.clear()
            elif not running and not ready:
                raise Failed(f'the imports of {sorted(todo)[:5]} form a cycle')
            else:
                for m in ready[:jobs - len(running)]:
                    todo.discard(m)
                    running.add(m)
                    threading.Thread(target=one, args=(m,)).start()
            if running:
                cond.wait()
    if failed:
        raise Failed('; '.join(failed))
    say(f'{len(done)} modules compiled')
    return sinks, stats


def contract(c, cfg, w, work, env, lean, say):
    """The record of one contract."""
    name = c['contract']
    src = os.path.join(cfg['root'], c['dir'])
    rec = {'contract': name, 'dir': src, 'ok': False, 'errors': [], 'inputs': {}, 'theorems': {}}
    t0 = time.monotonic()
    gen = os.path.join(work, name)
    try:
        for key, pat in INPUTS:
            f = os.path.join(src, pat.format(C=name))
            if not os.path.exists(f):
                raise Failed(f'input missing: {f}')
            rec['inputs'][key] = {'file': os.path.basename(f), 'sha256': sha256(f)}
            if rec['inputs'][key]['sha256'] != c['sha256'][key]:
                raise Failed(f'input {f} is not the one the list names (sha256 {rec["inputs"][key]["sha256"]}, listed {c["sha256"][key]})')
        for key in ('init_bin', 'runtime_bin'):
            with open(os.path.join(src, rec['inputs'][key]['file'])) as f:
                rec[key.replace('_bin', '_bytes')] = len(bytes.fromhex(f.read().strip().removeprefix('0x')))

        prefix = name + 'E2e'
        ns = 'Fe.Generated.' + name
        rec['namespace'] = ns
        os.makedirs(os.path.join(gen, prefix))
        args = [os.path.join(src, pat.format(C=name)) for _, pat in INPUTS] + [os.path.join(gen, prefix), prefix, name, '--ns', ns]
        g = 'scripts/GenInstance.lean'
        rc, s, mb, text = run(['lake', '--log-level=error', 'lean', g, '--', '--run', g, 'e2e', *args], w, None, gen + '.gen.log', cfg['timeout'])
        rec['generate'] = {'seconds': round(s, 1)}
        if rc != 0:
            raise Failed(f'the generator failed ({rc}): {" ".join(text.split())[-600:]}')
        mods = {os.path.relpath(os.path.join(d, f), gen)[:-len('.lean')].replace('/', '.'): os.path.join(d, f)
                for d, _, fs in os.walk(gen) for f in fs if f.endswith('.lean')}
        rec['modules'] = len(mods)
        if not mods:
            raise Failed('the generator wrote no module')
        say(f'{name}: generated {len(mods)} modules in {s:.1f} s')

        t1 = time.monotonic()
        env = {**env, 'LEAN_PATH': gen + ':' + env['LEAN_PATH']}
        sinks, stats = compile_all(mods, gen, lean, env, cfg['jobs'], cfg['timeout'], lambda x: say(f'{name}: {x}'))
        top = max(stats, key=lambda x: x['peak_mb'])
        rec['compile'] = {'seconds': round(time.monotonic() - t1, 1), 'sum_of_module_seconds': round(sum(x['seconds'] for x in stats), 1),
                          'peak_process_mb': top['peak_mb'], 'peak_module': top['module'], 'slowest': sorted(stats, key=lambda x: -x['seconds'])[:5]}

        rc, _, _, text = run([lean, '--run', os.path.join(HERE, 'e2e_audit.lean'), ns, ','.join(THEOREMS), *sinks], gen, env, gen + '.audit.log', cfg['timeout'])
        if rc != 0:
            raise Failed(f'reading the end theorems failed ({rc}): {" ".join(text.split())[:600]}')
        thms = json.loads(text)
        for t in THEOREMS:
            x = rec['theorems'][t] = thms[f'{ns}.{t}']
            if x['kind'] != 'theorem':
                rec['errors'].append(f'{ns}.{t}: ' + ('no such theorem' if x['kind'] == 'missing' else f'is not a theorem but of kind {x["kind"]}'))
            elif not set(x['axioms']) <= AXIOMS:
                rec['errors'].append(f'{ns}.{t} depends on {sorted(set(x["axioms"]) - AXIOMS)}')
        rec['ok'] = not rec['errors']
    except Failed as e:
        rec['errors'].append(str(e))
    rec['seconds'] = round(time.monotonic() - t0, 1)
    say(f"{name}: {'ok' if rec['ok'] else 'FAILED: ' + '; '.join(rec['errors'])[:800]} ({rec['seconds']} s)")
    return rec


def main():
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    w, out = os.path.realpath(sys.argv[1]), os.path.realpath(sys.argv[2])
    lst = os.environ['LAND_E2E_LIST']
    with open(lst) as f:
        spec = json.load(f)
    cfg = {'root': os.environ['LAND_E2E_ROOT'], 'jobs': int(os.environ['LAND_BUILD_THREADS']), 'timeout': int(os.environ['LAND_E2E_TIMEOUT'])}
    os.makedirs(out, exist_ok=True)
    if os.path.exists(os.path.join(out, 'EDONE')):
        sys.exit(f'already done: {out}')
    log = open(os.path.join(out, 'e2e.log'), 'a')

    def say(x):
        for f in (log, sys.stdout):
            print(time.strftime('%T'), x, file=f, flush=True)

    work = os.path.join(os.environ['LAND_TMP'], f'e2e-{os.getpid()}')
    os.makedirs(work)
    t0 = time.monotonic()
    tree = git(w, 'rev-parse', 'HEAD^{tree}')
    rec = {'ok': False, 'started': time.strftime('%Y-%m-%dT%H:%M:%S%z'), 'host': os.uname().nodename,
           'proofs': {'commit': git(w, 'rev-parse', 'HEAD'), 'tree': tree, 'dirty': bool(git(w, 'status', '--porcelain'))},
           'lean_toolchain': git(w, 'show', 'HEAD:lean-toolchain'), 'compilers': spec['compilers'], 'flags': spec['flags'],
           'list_sha256': sha256(lst), 'errors': [], 'contracts': []}
    if rec['proofs']['dirty']:
        rec['errors'].append('the worktree is dirty')
    # The dependencies: the revisions the manifest names.
    with open(os.path.join(w, 'lake-manifest.json')) as f:
        for p in json.load(f)['packages']:
            d = os.path.join(w, '.lake/packages', p['name'].strip('«»'))
            have = git(d, 'rev-parse', 'HEAD') if os.path.isdir(d) else 'missing'
            if p['type'] == 'git' and have != p['rev']:
                rec['errors'].append(f"package {p['name']} is at {have}, the manifest names {p['rev']}")
    # The compiled files are those of the checked-out sources: Lake has nothing to build.
    if subprocess.run(['lake', 'build', '--no-build', 'FeModel'], cwd=w, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode != 0:
        rec['errors'].append('the worktree is not built at its tree (lake build --no-build FeModel)')
    path, lean = landlib.overlay(w, os.path.join(work, 'overlay'))
    env = {**os.environ, 'LEAN_PATH': path, 'LEAN_NUM_THREADS': '2'}
    for c in spec['contracts']:
        rec['contracts'].append(contract(c, cfg, w, work, env, lean, say))
    if git(w, 'rev-parse', 'HEAD^{tree}') != tree or git(w, 'status', '--porcelain'):
        rec['errors'].append('the worktree changed during the run')
    rec['ok'] = not rec['errors'] and bool(rec['contracts']) and all(c['ok'] for c in rec['contracts'])
    rec['seconds'] = round(time.monotonic() - t0, 1)
    rec['peak_process_mb'] = max((c['compile']['peak_process_mb'] for c in rec['contracts'] if 'compile' in c), default=None)
    rec['peak_scope_mb'] = scope_peak()
    with open(os.path.join(out, 'e2e.json'), 'w') as f:
        json.dump(rec, f, indent=1)
        f.write('\n')
    for c in rec['contracts']:
        if not c['ok'] and os.path.isdir(os.path.join(work, c['contract'])):
            shutil.copytree(os.path.join(work, c['contract']), os.path.join(out, 'failed', c['contract']), ignore=shutil.ignore_patterns('*.olean*', '*.ilean'))
    shutil.rmtree(work)
    with open(os.path.join(out, 'EDONE'), 'w') as f:
        f.write('done\n')
    say(f"e2e {'ok' if rec['ok'] else 'FAILED'} in {rec['seconds']} s")
    return 0 if rec['ok'] else 1


if __name__ == '__main__':
    sys.exit(main())
