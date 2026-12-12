#!/usr/bin/env python3
"""Corpus-wide kernel proof generator, builder, and auditor for `slice3g`.

Discovers `.sidecar.json` files under one or more root directories (or an
explicit list), generates standalone `slice3g` proof directories via
`scripts/GenInstance.lean` (batch mode for fast single-startup generation),
builds and verifies `#print axioms` on every generated contract via
`scripts/run_kernel_instance.py`, and writes resumable per-contract telemetry
and a corpus-level summary.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import json
import re
import shutil
import subprocess
import sys
import threading
import time
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))
import run_kernel_instance as rki  # noqa: E402


def sanitize_ident(s: str) -> str:
    cleaned = re.sub(r"[^A-Za-z0-9_]", "_", s)
    if not cleaned or cleaned[0].isdigit():
        cleaned = "C_" + cleaned
    return cleaned


def discover_sidecars(roots: list[Path], only_file: Path | None) -> list[Path]:
    found: list[Path] = []
    for root in roots:
        if root.is_file() and root.name.endswith(".sidecar.json"):
            found.append(root.resolve())
        elif root.is_dir():
            found.extend(sorted(p.resolve() for p in root.rglob("*.sidecar.json")))
    # Deduplicate while preserving order
    seen: set[Path] = set()
    uniq: list[Path] = []
    for p in found:
        if p not in seen:
            seen.add(p)
            uniq.append(p)
    if only_file is not None:
        wanted = {
            line.strip()
            for line in only_file.read_text().splitlines()
            if line.strip() and not line.strip().startswith("#")
        }
        uniq = [
            p for p in uniq
            if str(p) in wanted or p.name in wanted or p.stem.replace(".sidecar", "") in wanted
        ]
    return uniq


def contract_slug(sidecar: Path) -> str:
    stem = sidecar.name
    if stem.endswith(".sidecar.json"):
        stem = stem[: -len(".sidecar.json")]
    # Include parent dir name if stem has no "__" (e.g., corpus-v24/top265v/Vault/Vault.sidecar.json)
    if "__" not in stem:
        stem = f"{sidecar.parent.name}__{stem}"
    return sanitize_ident(stem)


def run_batch_gen(
    repo_root: Path,
    jobs: list[tuple[str, Path, Path, str, str]],
    chunk_size: int,
    jobs_tsv: Path,
) -> dict[str, dict[str, Any]]:
    """Run `GenInstance.lean slice3g-batch` once for all contracts needing generation."""
    lines = [
        f"{slug}\t{sidecar}\t{out_dir}\t{mod_prefix}\t{name}"
        for slug, sidecar, out_dir, mod_prefix, name in jobs
    ]
    jobs_tsv.write_text("\n".join(lines) + "\n")

    cmd = [
        "lake",
        "--log-level=error",
        "lean",
        "scripts/GenInstance.lean",
        "--",
        "--run",
        "scripts/GenInstance.lean",
        "slice3g-batch",
        str(jobs_tsv),
        "--chunk",
        str(chunk_size),
    ]
    proc = subprocess.run(cmd, cwd=repo_root, capture_output=True, text=True)
    gen_results: dict[str, dict[str, Any]] = {}
    for line in proc.stdout.splitlines():
        if line.startswith("BATCH\t"):
            parts = line.split("\t", 4)
            if len(parts) >= 4:
                _, slug, status, elapsed_ms = parts[:4]
                detail = parts[4] if len(parts) > 4 else ""
                gen_results[slug] = {
                    "status": status,
                    "gen_s": round(int(elapsed_ms) / 1000.0, 3),
                    "detail": detail,
                }
    if proc.returncode != 0 and not gen_results:
        raise RuntimeError(
            f"GenInstance slice3g-batch failed (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}"
        )
    return gen_results


def write_outputs(out_dir: Path, records: list[dict[str, Any]]) -> None:
    tsv_lines = [
        "slug\tstatus\tgen_s\tmodules\twall_s\tsum_wall_s\tmax_rss_mb\taudit_ok\tsidecar\tdetail"
    ]
    for r in records:
        tsv_lines.append(
            f"{r['slug']}\t{r['status']}\t{r.get('gen_s', '')}\t"
            f"{r.get('modules', '')}\t{r.get('wall_s', '')}\t{r.get('sum_wall_s', '')}\t"
            f"{r.get('max_rss_mb', '')}\t{r.get('audit_ok', '')}\t{r['sidecar']}\t"
            f"{str(r.get('detail', '')).replace(chr(9), ' ').replace(chr(10), ' ')}"
        )
    (out_dir / "results.tsv").write_text("\n".join(tsv_lines) + "\n")

    counts: dict[str, int] = {}
    for r in records:
        counts[r["status"]] = counts.get(r["status"], 0) + 1

    passed = [r for r in records if r["status"] == "pass"]
    walls = sorted(r["wall_s"] for r in passed if isinstance(r.get("wall_s"), (int, float)))
    rsses = sorted(r["max_rss_mb"] for r in passed if isinstance(r.get("max_rss_mb"), (int, float)))

    def pct(xs: list[float], q: float) -> float:
        if not xs:
            return 0.0
        idx = min(len(xs) - 1, int(len(xs) * q))
        return round(xs[idx], 3)

    summary = {
        "total": len(records),
        "counts": counts,
        "pass_wall_sum_s": round(sum(walls), 2),
        "pass_wall_p50_s": pct(walls, 0.50),
        "pass_wall_p90_s": pct(walls, 0.90),
        "pass_wall_max_s": max(walls, default=0.0),
        "pass_rss_p50_mb": pct(rsses, 0.50),
        "pass_rss_p90_mb": pct(rsses, 0.90),
        "pass_rss_max_mb": max(rsses, default=0.0),
        "slowest_contracts": [
            {
                "slug": r["slug"],
                "wall_s": r.get("wall_s"),
                "max_rss_mb": r.get("max_rss_mb"),
                "modules": r.get("modules"),
            }
            for r in sorted(passed, key=lambda x: -(x.get("wall_s") or 0.0))[:20]
        ],
        "failures": [
            {"slug": r["slug"], "status": r["status"], "detail": r.get("detail", "")}
            for r in records
            if r["status"] not in ("pass", "refused")
        ],
        "records": records,
    }
    (out_dir / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")


def main() -> int:
    ap = argparse.ArgumentParser(description="Run corpus-wide slice3g kernel proofs and axiom audits.")
    ap.add_argument("--roots", nargs="+", type=Path, required=True, help="Sidecar root files or directories")
    ap.add_argument("--out-dir", type=Path, required=True, help="Output directory for generated instances & reports")
    ap.add_argument("--only", type=Path, default=None, help="Optional newline-separated filter of sidecar paths/names")
    ap.add_argument("--limit", type=int, default=0, help="Optional max number of contracts to process (0 = all)")
    ap.add_argument("--repo-root", type=Path, default=Path(__file__).resolve().parent.parent)
    ap.add_argument("--chunk", type=int, default=10, help="Inline chunk size (default: 10)")
    ap.add_argument("--light-jobs", type=int, default=4)
    ap.add_argument("--heavy-jobs", type=int, default=2)
    ap.add_argument("--contract-jobs", type=int, default=1, help="Concurrent contracts sharing the memory-budgeted worker pool")
    ap.add_argument("--lean-threads", type=int, default=2)
    ap.add_argument("--mem-budget-gb", type=float, default=14.0)
    ap.add_argument("--no-resume", action="store_true", help="Do not reuse already-passed contracts")
    ap.add_argument("--keep-oleans", action="store_true", help="Keep _build/ directories after pass")
    ap.add_argument("--gen-only", action="store_true", help="Only run batch generation, skip Lean kernel builds")
    args = ap.parse_args()

    repo_root = args.repo_root.resolve()
    out_dir = args.out_dir.resolve()
    contracts_dir = out_dir / "contracts"
    results_dir = out_dir / "results"
    contracts_dir.mkdir(parents=True, exist_ok=True)
    results_dir.mkdir(parents=True, exist_ok=True)

    sidecars = discover_sidecars(args.roots, args.only)
    if args.limit > 0:
        sidecars = sidecars[: args.limit]
    if not sidecars:
        print("No sidecars found.", file=sys.stderr)
        return 1

    print(f"Discovered {len(sidecars)} sidecar(s).", flush=True)

    # Disambiguate duplicate slugs if multiple roots contain same name
    slug_counts: dict[str, int] = {}
    items: list[tuple[str, Path, Path, str, str]] = []
    for sc in sidecars:
        base = contract_slug(sc)
        idx = slug_counts.get(base, 0)
        slug_counts[base] = idx + 1
        slug = base if idx == 0 else f"{base}_{idx}"
        c_dir = contracts_dir / slug
        mod_prefix = f"Gen_{slug}"
        items.append((slug, sc, c_dir, mod_prefix, slug))

    # Load resumed results and identify contracts needing generation
    records_by_slug: dict[str, dict[str, Any]] = {}
    to_gen: list[tuple[str, Path, Path, str, str]] = []
    for item in items:
        slug, sc, c_dir, mod_prefix, name = item
        res_file = results_dir / f"{slug}.json"
        if not args.no_resume and res_file.exists():
            prev = json.loads(res_file.read_text())
            if prev.get("status") in ("pass", "refused"):
                records_by_slug[slug] = prev
                continue
        if not args.no_resume and (c_dir / "manifest.json").exists():
            # Already generated in a prior run; skip regeneration
            continue
        to_gen.append(item)

    if to_gen:
        print(f"Batch-generating {len(to_gen)} contract(s) (chunk={args.chunk})...", flush=True)
        t_gen = time.monotonic()
        gen_map = run_batch_gen(repo_root, to_gen, args.chunk, out_dir / "batch_jobs.tsv")
        print(f"Batch generation finished in {time.monotonic() - t_gen:.1f}s.", flush=True)
    else:
        gen_map = {}

    t_all = time.monotonic()
    to_build: list[tuple[int, str, Path, Path, str]] = []
    for i, (slug, sc, c_dir, mod_prefix, _name) in enumerate(items, 1):
        if slug in records_by_slug:
            st_lbl = records_by_slug[slug]["status"].upper()
            print(f"[{i:3d}/{len(items):3d}] RESUME {st_lbl:8s}  {slug}", flush=True)
            continue

        g = gen_map.get(slug)
        if g is not None and g["status"] != "ok":
            status = "refused" if g["status"] == "refused" else "gen_error"
            rec = {
                "slug": slug,
                "sidecar": str(sc),
                "status": status,
                "gen_s": g["gen_s"],
                "detail": g["detail"],
            }
            (results_dir / f"{slug}.json").write_text(json.dumps(rec, indent=2) + "\n")
            records_by_slug[slug] = rec
            print(f"[{i:3d}/{len(items):3d}] {status.upper():11s}  {slug}  ({g['detail'][:90]})", flush=True)
            continue

        if not (c_dir / "manifest.json").exists():
            rec = {
                "slug": slug,
                "sidecar": str(sc),
                "status": "gen_error",
                "gen_s": g["gen_s"] if g else 0.0,
                "detail": "manifest.json missing after generation",
            }
            (results_dir / f"{slug}.json").write_text(json.dumps(rec, indent=2) + "\n")
            records_by_slug[slug] = rec
            print(f"[{i:3d}/{len(items):3d}] GEN_ERROR    {slug}  (manifest.json missing)", flush=True)
            continue

        if args.gen_only:
            rec = {
                "slug": slug,
                "sidecar": str(sc),
                "status": "generated",
                "gen_s": g["gen_s"] if g else 0.0,
                "detail": g["detail"] if g else "",
            }
            records_by_slug[slug] = rec
            continue

        to_build.append((i, slug, sc, c_dir, mod_prefix))

    if to_build:
        shared_pool = rki.ResourcePool(args.light_jobs, args.heavy_jobs, args.mem_budget_gb)
        lake_env = rki.get_lake_env(repo_root)
        io_lock = threading.Lock()

        def build_one(job: tuple[int, str, Path, Path, str]) -> None:
            i, slug, sc, c_dir, mod_prefix = job
            g = gen_map.get(slug)
            with io_lock:
                print(f"[{i:3d}/{len(items):3d}] BUILDING     {slug} ...", flush=True)
            build_dir = c_dir / "_build"
            try:
                summary = rki.build_instance(
                    instance_dir=c_dir,
                    repo_root=repo_root,
                    mod_prefix=mod_prefix,
                    build_dir=build_dir,
                    light_jobs=args.light_jobs,
                    heavy_jobs=args.heavy_jobs,
                    lean_threads=args.lean_threads,
                    mem_budget_gb=args.mem_budget_gb,
                    reuse_oleans=not args.no_resume,
                    quiet=True,
                    pool=shared_pool,
                    lake_env=lake_env,
                )
                (c_dir / "profile.json").write_text(json.dumps(summary, indent=2) + "\n")
                if summary["ok"]:
                    status = "pass"
                    detail = ""
                    if not args.keep_oleans and build_dir.exists():
                        shutil.rmtree(build_dir)
                elif summary["failed"]:
                    status = "build_fail"
                    f0 = summary["failed"][0]
                    err = (f0["stderr"] or f0["stdout"]).splitlines()
                    detail = f"{f0['module']}: {' | '.join(err[:3])}"
                else:
                    status = "audit_fail"
                    detail = "; ".join(summary["audit_errors"])

                rec = {
                    "slug": slug,
                    "sidecar": str(sc),
                    "status": status,
                    "gen_s": g["gen_s"] if g else 0.0,
                    "modules": f"{summary['built_modules']}/{summary['total_modules']}",
                    "wall_s": summary["wall_s"],
                    "sum_wall_s": summary["sum_wall_s"],
                    "max_rss_mb": summary["max_rss_mb"],
                    "audit_ok": summary["audit_ok"],
                    "axioms": summary["axioms"],
                    "detail": detail,
                }
            except Exception as exc:  # noqa: BLE001
                rec = {
                    "slug": slug,
                    "sidecar": str(sc),
                    "status": "build_fail",
                    "gen_s": g["gen_s"] if g else 0.0,
                    "detail": str(exc),
                }

            with io_lock:
                (results_dir / f"{slug}.json").write_text(json.dumps(rec, indent=2) + "\n")
                records_by_slug[slug] = rec
                if rec["status"] == "pass":
                    print(
                        f"[{i:3d}/{len(items):3d}] PASS         {slug:42s} "
                        f"{rec['wall_s']:6.2f}s  {rec['max_rss_mb']:6.1f} MB  ({rec['modules']} mods)",
                        flush=True,
                    )
                else:
                    print(
                        f"[{i:3d}/{len(items):3d}] {rec['status'].upper():11s}  {slug}  ({rec['detail'][:120]})",
                        flush=True,
                    )
                ordered = [records_by_slug[it[0]] for it in items if it[0] in records_by_slug]
                write_outputs(out_dir, ordered)

        cjobs = max(1, args.contract_jobs)
        if cjobs == 1:
            for job in to_build:
                build_one(job)
        else:
            with ThreadPoolExecutor(max_workers=cjobs) as ex:
                futs = [ex.submit(build_one, job) for job in to_build]
                for fut in as_completed(futs):
                    fut.result()

    ordered = [records_by_slug[it[0]] for it in items if it[0] in records_by_slug]
    write_outputs(out_dir, ordered)
    elapsed = round(time.monotonic() - t_all, 1)
    counts: dict[str, int] = {}
    for r in ordered:
        counts[r["status"]] = counts.get(r["status"], 0) + 1
    print(f"\nCORPUS DONE in {elapsed}s: {counts}", flush=True)
    bad = counts.get("build_fail", 0) + counts.get("audit_fail", 0) + counts.get("gen_error", 0)
    return 0 if bad == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
