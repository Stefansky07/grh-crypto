#!/usr/bin/env python3
"""Reproducible irreducibility and field-arithmetic benchmark."""

import argparse
import csv
import json
import platform
import random
import shlex
import subprocess
import sys
import time
from pathlib import Path

from common import Counter
from common.poly import powmod
from irreducible import ben_or_irreducible, construct_irreducible, rabin_irreducible, random_irreducible

CASES = [(2, 1), (2, 2), (2, 4), (2, 8), (3, 3), (3, 5), (5, 4), (7, 3), (11, 4), (13, 5), (17, 4), (19, 5), (31, 3)]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--smoke", action="store_true")
    parser.add_argument("--seconds", type=float, default=15.0)
    parser.add_argument("--out", "--output", dest="out", type=Path, required=True)
    args = parser.parse_args()
    if not 10 <= args.seconds <= 25:
        parser.error("--seconds must be between 10 and 25")
    cases = CASES[:3] if args.smoke else CASES
    rows = []
    for p, n in cases:
        start = time.perf_counter()
        dc = Counter()
        det = construct_irreducible(p, n, dc)
        det_time = time.perf_counter() - start
        rc = Counter()
        start = time.perf_counter()
        rand = random_irreducible(p, n, random.Random(2026), rc)
        rand_time = time.perf_counter() - start
        start = time.perf_counter()
        assert ben_or_irreducible(det, p)
        ben_time = time.perf_counter() - start
        rows.append({"p": p, "n": n, "det_candidates": dc.candidates,
                     "det_modpow": dc.modular_exponentiations, "det_seconds": f"{det_time:.8f}",
                     "random_candidates": rc.candidates, "random_modpow": rc.modular_exponentiations,
                     "random_seconds": f"{rand_time:.8f}", "ben_or_seconds": f"{ben_time:.8f}",
                     "poly": str(det)})
        assert rabin_irreducible(rand, p)
    repeats = max(1, int(args.seconds /
                         max(1e-6, sum(float(r["det_seconds"]) + float(r["random_seconds"])
                                       for r in rows))))
    started = time.perf_counter()
    for repeat in range(repeats):
        for p, n in cases:
            counter = Counter()
            poly = random_irreducible(
                p, n, random.Random(2026 + repeat * len(cases)), counter
            ) if repeat % 2 else construct_irreducible(p, n, counter)
            assert rabin_irreducible(poly, p)
    workload_seconds = time.perf_counter() - started
    args.out.mkdir(parents=True, exist_ok=True)
    with (args.out / "summary.csv").open("w", newline="") as fh:
        writer = csv.DictWriter(fh, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
    meta = {"seed": 2026, "cases": len(rows), "python": platform.python_version(),
            "commit": subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip(),
            "command": shlex.join([sys.executable, *sys.argv]),
            "pythonpath": "/workspace/grh-crypto-b",
            "cpu": platform.processor() or platform.machine(), "smoke": args.smoke,
            "target_seconds": args.seconds, "steady_state_repeats": repeats,
            "workload_seconds": workload_seconds}
    (args.out / "meta.json").write_text(json.dumps(meta, indent=2) + "\n")
    print(f"irreducible: {len(rows)} cases, seed 2026, workload {workload_seconds:.2f}s")


if __name__ == "__main__":
    main()
