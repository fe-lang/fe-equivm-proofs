#!/usr/bin/env python3
"""Build and audit a generated standalone slice3g/slice3f Lean instance.

Reads `manifest.json` from a generated instance directory, compiles modules in
topological order directly with `lean` (bypassing Lake's 5,500-job dependency
scan) using two-tier memory-bounded concurrency, records per-module wall time
and peak RSS via `/usr/bin/time -v`, and verifies `#print axioms` from
`Audit.lean`.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import threading
import time
from collections import defaultdict
from pathlib import Path
from typing import Any

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def detect_mod_prefix(instance_dir: Path) -> str:
    for fname in ("Audit.lean", "Slice3gRefines.lean", "ModOptChain.lean", "Refines.lean"):
        p = instance_dir / fname
        if p.exists():
            for line in p.read_text().splitlines():
                m = re.match(r"^import\s+([A-Za-z0-9_]+)\.[A-Za-z0-9_]+\s*$", line.strip())
                if m and m.group(1) not in ("Fe", "Std", "Init", "Lean", "Mathlib", "Ethereum"):
                    return m.group(1)
    raise RuntimeError(f"Could not auto-detect modPrefix in {instance_dir}; pass --mod-prefix")


def get_lake_env(repo_root: Path) -> tuple[str, str]:
    lean_path = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"],
        cwd=repo_root,
        text=True,
    ).strip()
    lean_bin = subprocess.check_output(
        ["lake", "env", "which", "lean"],
        cwd=repo_root,
        text=True,
    ).strip()
    return lean_bin, lean_path


def setup_fe_overlay(repo_root: Path, overlay_dir: Path) -> None:
    """Merge `fe-spec` and local repo `Fe/` .olean trees into a single overlay dir.

    Both `fe-spec/.lake/build/lib/lean/Fe` and `.lake/build/lib/lean/Fe` define
    disjoint subtrees under `Fe/`. Plain `LEAN_PATH` lookup stops at the first
    `Fe/` directory, so a merged symlink directory lets direct `lean` resolve
    both without per-module `--setup` JSON files.
    """
    fe_out = overlay_dir / "Fe"
    if fe_out.exists():
        shutil.rmtree(fe_out)
    fe_out.mkdir(parents=True, exist_ok=True)

    sources = [
        repo_root / ".lake" / "packages" / "fe-spec" / ".lake" / "build" / "lib" / "lean" / "Fe",
        repo_root / ".lake" / "build" / "lib" / "lean" / "Fe",
    ]
    for src in sources:
        if not src.exists():
            continue
        for entry in src.iterdir():
            dst = fe_out / entry.name
            if dst.exists() or dst.is_symlink():
                dst.unlink()
            dst.symlink_to(entry.resolve())


def parse_time_v(stderr_text: str) -> tuple[float | None, int | None, str]:
    """Extract (user_s, max_rss_kb, cleaned_stderr) from `/usr/bin/time -v` output."""
    rss_kb: int | None = None
    user_s: float | None = None
    clean_lines: list[str] = []
    in_time_block = False
    for line in stderr_text.splitlines():
        if line.startswith("\tCommand being timed:"):
            in_time_block = True
            continue
        if in_time_block:
            m_rss = re.search(r"Maximum resident set size \(kbytes\):\s*(\d+)", line)
            if m_rss:
                rss_kb = int(m_rss.group(1))
            m_usr = re.search(r"User time \(seconds\):\s*([0-9.]+)", line)
            if m_usr:
                user_s = float(m_usr.group(1))
            continue
        clean_lines.append(line)
    return user_s, rss_kb, "\n".join(clean_lines).strip()


def parse_audit_output(stdout_text: str) -> tuple[bool, dict[str, list[str]], list[str]]:
    """Parse `#print axioms` output (including multi-line wrapped lists) and verify standard axioms."""
    axioms_by_thm: dict[str, list[str]] = {}
    errors: list[str] = []
    for m1 in re.finditer(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", stdout_text, re.DOTALL):
        thm = m1.group(1)
        axs = [a.strip() for a in m1.group(2).split(",") if a.strip()]
        axioms_by_thm[thm] = axs
        bad = [a for a in axs if a not in ALLOWED_AXIOMS]
        if bad:
            errors.append(f"{thm}: forbidden axioms {bad}")
    for m2 in re.finditer(r"'([^']+)'\s+does not depend on any axioms", stdout_text):
        axioms_by_thm[m2.group(1)] = []
    if not axioms_by_thm:
        errors.append("no `#print axioms` lines found in Audit output")
    return (len(errors) == 0), axioms_by_thm, errors


class ResourcePool:
    """Shared memory-budgeted concurrency pool across one or more concurrent contract builds."""

    def __init__(self, light_jobs: int, heavy_jobs: int, mem_budget_gb: float) -> None:
        self.light_jobs = light_jobs
        self.heavy_jobs = heavy_jobs
        self.mem_budget_gb = mem_budget_gb
        self.lock = threading.Lock()
        self.cond = threading.Condition(self.lock)
        self.running_light = 0
        self.running_heavy = 0
        self.running_est_gb = 0.0

    def try_acquire_locked(self, tier: str, need_gb: float) -> bool:
        total = self.running_light + self.running_heavy
        if tier == "heavy":
            if self.running_heavy >= self.heavy_jobs:
                return False
            if total > 0 and self.running_est_gb + need_gb > self.mem_budget_gb:
                return False
            self.running_heavy += 1
        else:
            if self.running_light >= self.light_jobs:
                return False
            if total > 0 and self.running_est_gb + need_gb > self.mem_budget_gb:
                return False
            self.running_light += 1
        self.running_est_gb += need_gb
        return True

    def release_locked(self, tier: str, need_gb: float) -> None:
        if tier == "heavy":
            self.running_heavy -= 1
        else:
            self.running_light -= 1
        self.running_est_gb = max(0.0, self.running_est_gb - need_gb)
        self.cond.notify_all()


def build_instance(
    instance_dir: Path,
    repo_root: Path,
    mod_prefix: str | None = None,
    build_dir: Path | None = None,
    light_jobs: int = 4,
    heavy_jobs: int = 2,
    lean_threads: int = 2,
    mem_budget_gb: float = 14.0,
    reuse_oleans: bool = False,
    quiet: bool = False,
    pool: ResourcePool | None = None,
    lake_env: tuple[str, str] | None = None,
) -> dict[str, Any]:
    manifest_path = instance_dir / "manifest.json"
    if not manifest_path.exists():
        raise FileNotFoundError(f"manifest.json not found in {instance_dir}")

    entries: list[dict[str, Any]] = json.loads(manifest_path.read_text())
    if mod_prefix is None:
        mod_prefix = detect_mod_prefix(instance_dir)
    if build_dir is None:
        build_dir = instance_dir / "_build"

    olean_pkg_dir = build_dir / mod_prefix
    olean_pkg_dir.mkdir(parents=True, exist_ok=True)
    src_root = build_dir / "_src"
    src_pkg_dir = src_root / mod_prefix
    if src_pkg_dir.exists() or src_pkg_dir.is_symlink():
        if src_pkg_dir.is_symlink():
            src_pkg_dir.unlink()
        else:
            shutil.rmtree(src_pkg_dir)
    src_pkg_dir.mkdir(parents=True, exist_ok=True)
    for e in entries:
        m_src = instance_dir / f"{e['module']}.lean"
        m_dst = src_pkg_dir / f"{e['module']}.lean"
        if m_src.exists():
            try:
                os.link(m_src, m_dst)
            except OSError:
                shutil.copy2(m_src, m_dst)
    overlay_dir = build_dir / "_overlay"
    setup_fe_overlay(repo_root, overlay_dir)

    lean_bin, lake_lean_path = lake_env if lake_env is not None else get_lake_env(repo_root)
    env = os.environ.copy()
    env["LEAN_PATH"] = f"{overlay_dir}:{build_dir}:{lake_lean_path}"

    by_mod: dict[str, dict[str, Any]] = {e["module"]: e for e in entries}
    rdeps: dict[str, list[str]] = defaultdict(list)
    indeg: dict[str, int] = {}
    for e in entries:
        m = e["module"]
        deps = [d for d in e.get("deps", []) if d in by_mod]
        indeg[m] = len(deps)
        for d in deps:
            rdeps[d].append(m)

    # Topological parallel scheduler with two-tier concurrency + estimated memory cap
    ready_heavy: list[str] = []
    ready_light: list[str] = []
    for m, deg in indeg.items():
        if deg == 0:
            if by_mod[m].get("tier") == "heavy":
                ready_heavy.append(m)
            else:
                ready_light.append(m)

    if pool is None:
        pool = ResourcePool(light_jobs, heavy_jobs, mem_budget_gb)
    cond = pool.cond
    local_running = 0
    done_count = 0
    total_count = len(entries)
    failed: list[dict[str, Any]] = []
    results: dict[str, dict[str, Any]] = {}
    audit_stdout = ""
    t0_all = time.monotonic()

    # Detect unusually large contracts (e.g. -O0 Modexp) so Layer 0/1 modules serialize cleanly.
    total_src_mb = sum(
        (instance_dir / f"{m}.lean").stat().st_size / (1024 * 1024)
        for m in by_mod
        if (instance_dir / f"{m}.lean").exists()
    )

    def est_gb(mod: str, tier: str) -> float:
        src_path = instance_dir / f"{mod}.lean"
        size_mb = src_path.stat().st_size / (1024 * 1024) if src_path.exists() else 0.0
        if tier == "heavy":
            base = 5.5
        elif mod.startswith("Mod_CleanupX") or mod.startswith("Validate"):
            base = 3.5
        elif re.match(r"^Mod_Inl\d+_C\d+$", mod):
            base = 2.5
        elif mod in ("Audit", "PlaceCheck", "CheckSpills") or mod.startswith("Slice1"):
            base = 2.0
        else:
            base = 1.2
        if size_mb > 0.6:
            base = max(base, min(11.0, 2.0 + size_mb * 3.0))
        if total_src_mb > 4.0 and (mod.endswith("Check") or mod in ("CheckSpills", "Refines", "Slice3gRefines")):
            base = max(base, 6.5)
        return base

    def run_one(mod: str, mod_est: float) -> None:
        nonlocal local_running, done_count, audit_stdout
        info = by_mod[mod]
        tier = info.get("tier", "light")
        layer = info.get("layer", 0)
        src = instance_dir / f"{mod}.lean"
        olean = olean_pkg_dir / f"{mod}.olean"
        is_audit = (mod == "Audit")

        skipped = False
        t_start = time.monotonic()
        user_s: float | None = 0.0
        rss_kb: int | None = 0
        rc = 0
        out_txt = ""
        err_txt = ""

        if reuse_oleans and not is_audit and olean.exists():
            src_mtime = src.stat().st_mtime
            ol_mtime = olean.stat().st_mtime
            deps_ok = all(
                (olean_pkg_dir / f"{d}.olean").exists()
                and (olean_pkg_dir / f"{d}.olean").stat().st_mtime <= ol_mtime
                for d in info.get("deps", [])
                if d in by_mod
            )
            if ol_mtime >= src_mtime and deps_ok:
                skipped = True

        if not skipped:
            src_rel = src_pkg_dir / f"{mod}.lean"
            cmd = ["/usr/bin/time", "-v", lean_bin, "-R", str(src_root), "-j", str(lean_threads), str(src_rel)]
            if not is_audit:
                cmd += ["-o", str(olean)]
            proc = subprocess.run(cmd, env=env, capture_output=True, text=True)
            rc = proc.returncode
            out_txt = proc.stdout
            user_s, rss_kb, err_txt = parse_time_v(proc.stderr)

        wall_s = time.monotonic() - t_start
        rec = {
            "module": mod,
            "layer": layer,
            "tier": tier,
            "wall_s": round(wall_s, 3),
            "user_s": round(user_s, 3) if user_s is not None else None,
            "peak_rss_mb": round(rss_kb / 1024.0, 1) if rss_kb is not None else None,
            "skipped": skipped,
            "rc": rc,
        }

        with cond:
            local_running -= 1
            results[mod] = rec
            if rc != 0:
                failed.append({"module": mod, "rc": rc, "stdout": out_txt, "stderr": err_txt})
            else:
                if is_audit:
                    audit_stdout = out_txt
                done_count += 1
                if not quiet:
                    tag = "SKIP" if skipped else "OK  "
                    rss_str = f"{rec['peak_rss_mb']:6.1f} MB" if rec["peak_rss_mb"] is not None else "   n/a   "
                    print(
                        f"[{done_count:3d}/{total_count:3d}] {tag} L{layer} {tier:5s} "
                        f"{wall_s:6.2f}s  {rss_str}  {mod}",
                        flush=True,
                    )
                for nxt in rdeps[mod]:
                    indeg[nxt] -= 1
                    if indeg[nxt] == 0:
                        if by_mod[nxt].get("tier") == "heavy":
                            ready_heavy.append(nxt)
                        else:
                            ready_light.append(nxt)
            pool.release_locked(tier, mod_est)

    threads: list[threading.Thread] = []
    with cond:
        while True:
            if failed:
                if local_running == 0:
                    break
                cond.wait()
                continue

            launched = False
            # Launch ready heavy modules first (critical path), then light modules
            ready_heavy.sort(key=lambda m: (by_mod[m].get("layer", 0), -len(rdeps[m]), m))
            ready_light.sort(key=lambda m: (by_mod[m].get("layer", 0), -len(rdeps[m]), m))

            while ready_heavy:
                m = ready_heavy[0]
                need = est_gb(m, "heavy")
                if not pool.try_acquire_locked("heavy", need):
                    break
                ready_heavy.pop(0)
                local_running += 1
                t = threading.Thread(target=run_one, args=(m, need), daemon=True)
                threads.append(t)
                t.start()
                launched = True

            while ready_light:
                m = ready_light[0]
                need = est_gb(m, "light")
                if not pool.try_acquire_locked("light", need):
                    break
                ready_light.pop(0)
                local_running += 1
                t = threading.Thread(target=run_one, args=(m, need), daemon=True)
                threads.append(t)
                t.start()
                launched = True

            if done_count == total_count and local_running == 0:
                break
            if not launched:
                if local_running == 0 and (pool.running_light + pool.running_heavy) == 0:
                    # Cycle or missing dependency
                    remaining = [m for m, d in indeg.items() if d > 0]
                    failed.append({"module": "<scheduler>", "rc": 1, "stdout": "", "stderr": f"deadlock on {remaining}"})
                    break
                cond.wait()

    for t in threads:
        t.join()

    total_wall = round(time.monotonic() - t0_all, 3)
    mod_list = [results[e["module"]] for e in entries if e["module"] in results]
    max_rss_mb = max((r["peak_rss_mb"] or 0.0 for r in mod_list), default=0.0)
    sum_wall_s = round(sum(r["wall_s"] for r in mod_list), 3)

    audit_ok = False
    axioms: dict[str, list[str]] = {}
    audit_errors: list[str] = []
    if not failed and "Audit" in results:
        audit_ok, axioms, audit_errors = parse_audit_output(audit_stdout)

    return {
        "instance_dir": str(instance_dir),
        "mod_prefix": mod_prefix,
        "ok": (len(failed) == 0 and audit_ok),
        "total_modules": total_count,
        "built_modules": len(mod_list),
        "wall_s": total_wall,
        "sum_wall_s": sum_wall_s,
        "max_rss_mb": round(max_rss_mb, 1),
        "audit_ok": audit_ok,
        "axioms": axioms,
        "audit_errors": audit_errors,
        "failed": failed,
        "modules": mod_list,
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Build and audit a generated slice3g/slice3f Lean instance.")
    ap.add_argument("instance_dir", type=Path)
    ap.add_argument("--mod-prefix", default=None)
    ap.add_argument("--build-dir", type=Path, default=None)
    ap.add_argument("--repo-root", type=Path, default=Path(__file__).resolve().parent.parent)
    ap.add_argument("--light-jobs", type=int, default=4)
    ap.add_argument("--heavy-jobs", type=int, default=2)
    ap.add_argument("--lean-threads", type=int, default=2)
    ap.add_argument("--mem-budget-gb", type=float, default=14.0)
    ap.add_argument("--reuse-oleans", action="store_true")
    ap.add_argument("--clean-build", action="store_true", help="Remove _build directory after successful audit")
    ap.add_argument("--json-out", type=Path, default=None)
    ap.add_argument("--quiet", action="store_true")
    args = ap.parse_args()

    inst_dir = args.instance_dir.resolve()
    build_dir = args.build_dir.resolve() if args.build_dir else (inst_dir / "_build")

    summary = build_instance(
        instance_dir=inst_dir,
        repo_root=args.repo_root.resolve(),
        mod_prefix=args.mod_prefix,
        build_dir=build_dir,
        light_jobs=args.light_jobs,
        heavy_jobs=args.heavy_jobs,
        lean_threads=args.lean_threads,
        mem_budget_gb=args.mem_budget_gb,
        reuse_oleans=args.reuse_oleans,
        quiet=args.quiet,
    )

    json_out = args.json_out or (inst_dir / "profile.json")
    json_out.write_text(json.dumps(summary, indent=2) + "\n")

    if summary["failed"]:
        print("\n=== BUILD FAILURES ===", file=sys.stderr)
        for f in summary["failed"]:
            print(f"\n--- {f['module']} (rc={f['rc']}) ---", file=sys.stderr)
            if f["stdout"]:
                print(f["stdout"], file=sys.stderr)
            if f["stderr"]:
                print(f["stderr"], file=sys.stderr)
        return 1

    print("\n=== TOP 15 SLOWEST MODULES ===")
    for r in sorted(summary["modules"], key=lambda x: -x["wall_s"])[:15]:
        print(
            f"  {r['wall_s']:6.2f}s  {(r['peak_rss_mb'] or 0):6.1f} MB  "
            f"L{r['layer']} {r['tier']:5s}  {r['module']}"
        )

    print("\n=== AXIOM AUDIT ===")
    for thm, axs in summary["axioms"].items():
        print(f"  {thm}: {axs}")
    if summary["audit_errors"]:
        for e in summary["audit_errors"]:
            print(f"  ERROR: {e}", file=sys.stderr)

    print(
        f"\nSUMMARY: ok={summary['ok']}  modules={summary['built_modules']}/{summary['total_modules']}  "
        f"wall={summary['wall_s']}s  sum_wall={summary['sum_wall_s']}s  max_rss={summary['max_rss_mb']} MB"
    )

    if summary["ok"] and args.clean_build and build_dir.exists():
        shutil.rmtree(build_dir)

    return 0 if summary["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
