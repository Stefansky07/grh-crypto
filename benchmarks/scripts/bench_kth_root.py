#!/usr/bin/env python3
"""Benchmark certified higher roots and least prime-power nonresidues."""

import argparse
import csv
import json
from pathlib import Path
import platform
import random
import statistics
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

from kth_root import all_kth_roots, kth_root, least_q_nonresidue
from sympy import factorint, nextprime


CASES = [(17, 8), (97, 32), (257, 128), (65537, 256), (786433, 1024),
         ((1 << 31) - 1, 64), ((1 << 61) - 1, 128), (786433, 2),
         ((1 << 61) - 1, 2), (65537, 4), ((1 << 31) - 1, 8)]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--smoke", action="store_true")
    parser.add_argument("--repeats", type=int, default=300)
    args = parser.parse_args()
    if args.smoke:
        args.output = args.output.with_name(args.output.name + "_run")
        args.repeats = 1
    seed = 2026
    rng = random.Random(seed)
    args.output.mkdir(parents=True, exist_ok=True)
    rows = []
    for p, k in CASES:
        factors = factorint(p - 1)
        x = rng.randrange(2, p)
        a = pow(x, k, p)
        times = []
        for _ in range(args.repeats):
            start = time.perf_counter()
            result = kth_root(a, k, p, factors)
            times.append(time.perf_counter() - start)
            assert result.value is not None and pow(result.value, k, p) == a
        rows.append({"kind": "root", "p": p, "k": k, "a": a, "witness": x,
            "root_count": result.root_count, "value": result.value,
            "candidates": result.candidates,
            "symbol_evaluations": result.symbol_evaluations,
            "modular_exponentiations": result.modular_exponentiations,
            "corrections": result.corrections,
            "nonresidues": ";".join(f"{q}:{v}" for q, v in result.nonresidues),
            "median_seconds": statistics.median(times), "repeats": args.repeats})
    for p, q in [(13, 2), (17, 2), (97, 2), (257, 2), (65537, 2),
                 (786433, 3), ((1 << 31) - 1, 2), ((1 << 61) - 1, 2)]:
        times = []
        for _ in range(args.repeats):
            start = time.perf_counter()
            result = least_q_nonresidue(p, q)
            times.append(time.perf_counter() - start)
        rows.append({"kind": "nonresidue", "p": p, "k": q, "a": "", "witness": "",
            "root_count": "", "value": result.value, "candidates": result.candidates,
            "symbol_evaluations": result.evaluations,
            "modular_exponentiations": result.evaluations, "corrections": 0,
            "nonresidues": f"{q}:{result.value}",
            "median_seconds": statistics.median(times), "repeats": args.repeats})
    fields = list(rows[0])
    with (args.output / "results.csv").open("w", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=fields)
        writer.writeheader()
        writer.writerows(rows)
    metadata = {"seed": seed, "repeats": args.repeats,
        "python": platform.python_version(), "platform": platform.platform(),
        "git_head": subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()}
    (args.output / "metadata.json").write_text(json.dumps(metadata, indent=2))
    print(f"Higher-root benchmark: {len(rows)} rows written to {args.output}")


if __name__ == "__main__":
    main()
