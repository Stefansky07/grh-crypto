#!/usr/bin/env python3
"""Benchmark explicit root-induced finite-field isomorphisms."""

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
from common.poly import add, divmod_poly, mul
from field_iso import isomorphism
from irreducible import random_irreducible

CASES = [(2, 1), (2, 2), (2, 4), (2, 6), (3, 3), (3, 4),
         (5, 2), (5, 3), (7, 2), (11, 2)]


def run_case(p, n, seed):
    f = random_irreducible(p, n, random.Random(seed))
    candidates = [random_irreducible(p, n, random.Random(seed + k))
                  for k in range(1, 20)]
    g = next((h for h in candidates if h != f), f)
    rng = random.Random(seed)
    values = [{i: rng.randrange(p) for i in range(n)} for _ in range(8)]
    values = [divmod_poly(value, f, p)[1] for value in values]
    counter = Counter()
    start = time.perf_counter()
    iso = isomorphism(f, g, p, counter)
    construct_seconds = time.perf_counter() - start
    start = time.perf_counter()
    for value in values:
        canonical = divmod_poly(value, f, p)[1]
        image = iso.apply(canonical)
        assert iso.inverse(image) == canonical
        assert iso.apply(iso.inverse(image)) == image
    for a, b in zip(values, values[1:]):
        assert iso.apply(mul(a, b, p)) == divmod_poly(
            mul(iso.apply(a), iso.apply(b), p), g, p
        )[1]
        assert iso.apply(add(a, b, p)) == divmod_poly(
            add(iso.apply(a), iso.apply(b), p), g, p
        )[1]
    verify_seconds = time.perf_counter() - start
    return {"p": p, "n": n, "seed": seed, "candidates": counter.candidates,
            "construct_seconds": f"{construct_seconds:.8f}",
            "verify_seconds": f"{verify_seconds:.8f}"}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--smoke", action="store_true")
    parser.add_argument("--seconds", type=float, default=15.0)
    parser.add_argument("--out", "--output", dest="out", type=Path, required=True)
    args = parser.parse_args()
    if not 10 <= args.seconds <= 25:
        parser.error("--seconds must be between 10 and 25")
    cases = CASES[:3] if args.smoke else CASES
    started = time.perf_counter()
    rows = [run_case(p, n, 2026 + i) for i, (p, n) in enumerate(cases)]
    repeats = 0
    while time.perf_counter() - started < args.seconds:
        for i, (p, n) in enumerate(cases):
            run_case(p, n, 2026 + (repeats + 1) * len(cases) + i)
        repeats += 1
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
    print(f"field_iso: {len(rows)} cases, seed 2026, workload {workload_seconds:.2f}s")


if __name__ == "__main__":
    main()
