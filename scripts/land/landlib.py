"""landlib.py: what the stages that run `lean` on a built worktree share.

  landlib.py overlay WORKTREE DIR   build the module overlay of WORKTREE in DIR and print the LEAN_PATH to use

The package and its dependency fe-spec both have modules below `Fe`, and plain LEAN_PATH lookup takes the first directory that
has a `Fe`.  The overlay is one directory of links to the compiled files of both: for the package, only of modules whose
sources are in the worktree's checked-out tree (an .olean left by a tree built earlier is not linked, so an import of a
module that is gone fails), and nothing from any other worktree."""
import os
import re
import subprocess
import sys

PARTS = ('.olean', '.olean.server', '.olean.private', '.ir')


def out(cmd, cwd):
    return subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, check=True).stdout


def lean_files(repo):
    return [f for f in out(['git', 'ls-files', '-z', '*.lean'], repo).split('\0') if f]


def link_tree(root, build, sources, links):
    """Link the compiled parts of each source `A/B.lean` (module A.B) from build/ into root/; returns the modules linked."""
    n = 0
    for src in sources:
        stem = src[:-len('.lean')]
        if not os.path.exists(os.path.join(build, stem + '.olean')):
            continue
        n += 1
        for part in PARTS:
            f = os.path.join(build, stem + part)
            if not os.path.exists(f):
                continue
            if stem + part in links:
                raise SystemExit(f'landlib: module {stem} is in two packages')
            links[stem + part] = f
            dst = os.path.join(root, stem + part)
            os.makedirs(os.path.dirname(dst), exist_ok=True)
            os.symlink(f, dst)
    return n


def overlay(worktree, root):
    """(LEAN_PATH, path of the lean binary) for WORKTREE's own build, with the overlay made in root (a new directory)."""
    w = os.path.realpath(worktree)
    os.makedirs(root)
    tracked = [f for f in lean_files(w) if not f.startswith('scripts/')]
    own = os.path.join(w, '.lake/build/lib/lean')
    links = {}
    if not link_tree(root, own, tracked, links):
        raise SystemExit(f'landlib: nothing is built in {own}')
    if any(not os.path.realpath(f).startswith(w + '/.lake/build/') for f in links.values()):
        raise SystemExit(f'landlib: compiled files of {w} are links to another worktree')
    spec = os.path.join(w, '.lake/packages/fe-spec')
    link_tree(root, os.path.join(spec, '.lake/build/lib/lean'), [f for f in lean_files(spec) if f != 'lakefile.lean'], links)
    env = out(['lake', 'env', 'printenv', 'LEAN_PATH'], w).strip().split(':')
    env = [os.path.normpath(os.path.join(w, p)) for p in env if p]
    drop = {os.path.realpath(own), os.path.realpath(os.path.join(spec, '.lake/build/lib/lean'))}
    path = [root] + [p for p in env if os.path.realpath(p) not in drop]
    return ':'.join(path), out(['lake', 'env', 'which', 'lean'], w).strip()


IMPORT_RE = re.compile(r'(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([^\s-]+)')


def header_imports(text):
    """The modules a Lean source imports: its header, before the first other command (comments may stand between)."""
    res, i = [], 0
    while True:
        while i < len(text) and text[i].isspace():
            i += 1
        if text.startswith('/-', i):
            depth, i = 1, i + 2
            while depth and i < len(text):
                if text.startswith('/-', i):
                    depth, i = depth + 1, i + 2
                elif text.startswith('-/', i):
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
            continue
        if text.startswith('--', i):
            i = text.find('\n', i)
            if i < 0:
                return res
            continue
        m = re.compile(r'(?:module|prelude)\b').match(text, i)
        if m:
            i = m.end()
            continue
        m = IMPORT_RE.match(text, i)
        if not m:
            return res
        res.append(m.group(1))
        i = m.end()


if __name__ == '__main__':
    if len(sys.argv) != 4 or sys.argv[1] != 'overlay':
        sys.exit(__doc__)
    print(overlay(sys.argv[2], sys.argv[3])[0])
