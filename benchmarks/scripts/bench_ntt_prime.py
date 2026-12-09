#!/usr/bin/env python3
"""Benchmark progression search and certified power-of-two NTT convolution."""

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

from ntt import convolution, intt, make_ntt_context, ntt
from prime_search import search_ntt_prime


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--smoke", action="store_true")
    parser.add_argument("--repeats", type=int, default=8)
    args = parser.parse_args()
    if args.smoke:
        args.output = args.output.with_name(args.output.name + "_run")
    seed = 2026
    args.output.mkdir(parents=True, exist_ok=True)
    rows = []
    for n in (1 << 8, 1 << 10):
        for strategy in ("sequential", "sieve", "random"):
            start = time.perf_counter()
            result = search_ntt_prime(n, 62, strategy=strategy, seed=seed)
            search_time = time.perf_counter() - start
            if strategy == "sequential":
                from sympy import factorint
                context = make_ntt_context(result.p, n, factorint(result.p - 1))
            if strategy == "sequential":
                rng = random.Random(seed + n)
                a = [rng.randrange(context.p) for _ in range(n)]
                b = [rng.randrange(context.p) for _ in range(n)]
                times = []
                for _ in range(1 if args.smoke else args.repeats):
                    start = time.perf_counter()
                    transformed = ntt(context, a)
                    assert intt(context, transformed) == a
                    product = convolution(context, a[:n // 2], b[:n // 2])
                    times.append(time.perf_counter() - start)
            else:
                times = [float("nan")] * args.repeats
                product = [float("nan")]
            rows.append({"n": n, "strategy": strategy, "p": result.p,
                "c": result.c, "candidates": result.candidates,
                "primality_tests": result.primality_tests,
                "search_seconds": search_time,
                "median_seconds": statistics.median(times) if strategy == "sequential" else "",
                "min_seconds": min(times) if strategy == "sequential" else "",
                "max_seconds": max(times) if strategy == "sequential" else "",
                "product_prefix": product[0] if strategy == "sequential" else "", "seed": seed})
    with (args.output / "results.csv").open("w", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=rows[0])
        writer.writeheader()
        writer.writerows(rows)
    metadata = {"seed": seed, "python": platform.python_version(),
        "platform": platform.platform(), "git_head": subprocess.check_output(
            ["git", "rev-parse", "HEAD"], text=True).strip()}
    (args.output / "metadata.json").write_text(json.dumps(metadata, indent=2))
    print(f"NTT benchmark: {len(rows)} rows written to {args.output}")


if __name__ == "__main__":
    main()
