#!/usr/bin/env python3
"""Benchmark direct exact-order scans and certified primitive-root powering."""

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

COMPLETE = {}

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

from common import Counter
from generator import (
    least_order_d_element, make_subgroup_context,
    subgroup_generator_from_primitive_root,
)

FIXED = ((2, 1), (41, 8), (97, 12), (65537, 16))
STRATEGIES = ("per_factor", "shared_power")


def sample_inputs(bits, count, seed):
    from sympy import divisors, factorint, nextprime, primitive_root

    rng = random.Random(seed + bits)
    rows = []
    while len(rows) < count:
        p = int(nextprime(rng.getrandbits(bits) | (1 << (bits - 1)) | 1))
        d = int(rng.choice(tuple(divisors(p - 1))[1:-1]))
        rows.append((p, d, tuple(sorted(factorint(d))),
                     tuple(sorted(factorint(p - 1))), int(primitive_root(p))))
    return rows


def timed_search(p, d, factors, strategy, limit=None, primitive=False):
    if limit is not None:
        return None, Counter(), 0.0
    counter = Counter()
    context = make_subgroup_context(p, d, factors,
        complete_prime_factors=None if primitive is False else COMPLETE[p, d])
    started = time.perf_counter()
    if primitive:
        result = subgroup_generator_from_primitive_root(
            context, strategy=strategy, counter=counter)
    else:
        result = least_order_d_element(context, strategy=strategy,
                                       limit=limit, counter=counter)
    elapsed = time.perf_counter() - started
    if pow(result.value, d, p) != 1 or any(
            pow(result.value, d // q, p) == 1 for q in factors):
        raise AssertionError("exact-order certificate failed")
    return result, counter, elapsed


def parse_args():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--smoke", action="store_true")
    parser.add_argument("--repeats", type=int, default=20)
    args = parser.parse_args()
    if args.smoke:
        args.output = args.output.with_name(args.output.name + "_run")
    return args


def main():
    parser = argparse.ArgumentParser()
    args = parse_args()
    seed = 2026
    from sympy import factorint
    fixed = [(p, d, tuple(sorted(factorint(d)))) for p, d in FIXED]
    random_rows = [] if args.smoke else [
        sample_inputs(bits, 20, seed) for bits in (16, 32, 64)]
    inputs = fixed + [row[:3] for group in random_rows for row in group]
    args.output.mkdir(parents=True, exist_ok=True)
    for index, (p, d, factors) in enumerate(inputs):
        from sympy import factorint
        COMPLETE[p, d] = tuple(sorted(factorint(p - 1)))
        for strategy in STRATEGIES:
            for mode in ("direct", "primitive_power"):
                if mode == "direct" and p > 100000:
                    times = [0.0] * args.repeats
                    last = (None, Counter(), 0.0)
                else:
                    times = []
                    for _ in range(1 if args.smoke else args.repeats):
                        last = timed_search(p, d, factors, strategy,
                            primitive=mode == "primitive_power")
                        times.append(last[2])
                result, counter, _ = last
                if result is None:
                    continue
                record = {
                    "case": index, "bits": p.bit_length(), "p": p, "d": d,
                    "prime_factors": list(factors), "strategy": strategy,
                    "mode": mode, "value": None if result is None else result.value,
                    "candidates": counter.candidates,
                    "modular_exponentiations": counter.modular_exponentiations,
                    "certificate_cost": 0 if result is None else result.check.cost.invocations,
                    "median_seconds": statistics.median(times),
                    "min_seconds": min(times), "max_seconds": max(times),
                    "seed": seed,
                }
                path = args.output / f"case_{index:02d}.csv"
                write_header = not path.exists()
                with path.open("a", newline="") as handle:
                    writer = csv.DictWriter(handle, fieldnames=record)
                    if write_header:
                        writer.writeheader()
                    writer.writerow(record)
    metadata = {"seed": seed, "python": platform.python_version(),
                "platform": platform.platform(),
                "git_head": subprocess.check_output(
                    ["git", "rev-parse", "HEAD"], text=True).strip()}
    (args.output / "metadata.json").write_text(json.dumps(metadata, indent=2))
    print(f"subgroup benchmark: {len(inputs)} inputs written to {args.output}")


if __name__ == "__main__":
    main()
