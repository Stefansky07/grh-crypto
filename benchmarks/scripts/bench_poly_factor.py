#!/usr/bin/env python3
"""Reproducible SFF/DDF/EDF benchmark, deterministic versus seeded random."""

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
from common.poly import from_coeffs, mul
from poly_factor import factor_with_multiplicity

CASES = [(2, 8), (2, 12), (3, 6), (3, 9), (5, 5), (5, 8), (7, 4), (7, 6)]


def make_case(p, n, rng):
    """Seed-generated monic polynomial with a nonzero constant term."""
    coeffs = [1] + [rng.randrange(p) for _ in range(n - 1)] + [1]
    return from_coeffs(coeffs, p)


def run_once(p, f, randomized):
    counter = Counter()
    start = time.perf_counter()
    factors = factor_with_multiplicity(
        f, p, random.Random(2026) if randomized else None, counter
    )
    elapsed = time.perf_counter() - start
    check = {0: 1}
    for h, k in factors:
        for _ in range(k):
            check = mul(check, h, p)
    assert check == f
    return elapsed, counter, factors


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--smoke", action="store_true")
    parser.add_argument("--seconds", type=float, default=15.0)
    parser.add_argument("--out", "--output", dest="out", type=Path, required=True)
    args = parser.parse_args()
    cases = CASES[:2] if args.smoke else CASES
    if not 10 <= args.seconds <= 25:
        parser.error("--seconds must be between 10 and 25")
    generated = [(p, n, make_case(p, n, random.Random(2026 + i)))
                 for i, (p, n) in enumerate(cases)]
    rows = []
    for p, n, f in generated:
        start = time.perf_counter()
        dc, rc = Counter(), Counter()
        det = factor_with_multiplicity(f, p, None, dc)
        det_time = time.perf_counter() - start
        start = time.perf_counter()
        rand = factor_with_multiplicity(f, p, random.Random(2026), rc)
        rand_time = time.perf_counter() - start
        assert det == rand
        check = {0: 1}
        for h, k in det:
            for _ in range(k):
                check = mul(check, h, p)
        assert check == f
        rows.append({"p": p, "n": n, "factors": len(det),
                     "det_candidates": dc.candidates,
                     "det_modpow": dc.modular_exponentiations,
                     "det_seconds": f"{det_time:.8f}",
                     "random_candidates": rc.candidates,
                     "random_modpow": rc.modular_exponentiations,
                     "random_seconds": f"{rand_time:.8f}",
                     "poly": str(f)})
    repeats = max(1, int(args.seconds /
                         max(1e-6, sum(float(r["det_seconds"]) + float(r["random_seconds"])
                                       for r in rows))))
    started = time.perf_counter()
    for repeat in range(repeats):
        for p, n, f in generated:
            run_once(p, f, repeat % 2 == 1)
    workload_seconds = time.perf_counter() - started
    for row, (p, _, f) in zip(rows, generated):
        # Per-case steady-state measurements, one deterministic and one random run.
        dt, dc, det = run_once(p, f, False)
        rt, rc, rand = run_once(p, f, True)
        assert det == rand
        row.update(det_seconds=f"{dt:.8f}", random_seconds=f"{rt:.8f}",
                   det_modpow=dc.modular_exponentiations,
                   random_modpow=rc.modular_exponentiations,
                   det_candidates=dc.candidates, random_candidates=rc.candidates)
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
    print(f"poly_factor: {len(rows)} cases, seed 2026, workload {workload_seconds:.2f}s")


if __name__ == "__main__":
    main()
