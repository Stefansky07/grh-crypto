#!/usr/bin/env python3
"""Measure least non-residue searches on fixed seeds."""

import argparse
import csv
import hashlib
import json
import math
from pathlib import Path
import platform
import random
import statistics
import subprocess
import sympy
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

from common import Counter
from common.field import legendre_symbol
from nonresidue import certified_log_square_bound, least_nonresidue_integer_scan, least_nonresidue_random, least_nonresidue_scan


def sample_primes(bits: int, count: int, seed: int) -> list[int]:
    rng = random.Random(seed + bits)
    from sympy import nextprime
    primes = []
    while len(primes) < count:
        candidate = int(nextprime(rng.getrandbits(bits) | (1 << (bits - 1)) | 1))
        primes.append(candidate)
    return primes


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--bits", nargs="+", type=int, default=[16, 32, 64])
    parser.add_argument("--samples", type=int, default=20)
    parser.add_argument("--seed", type=int, default=2026)
    parser.add_argument("--smoke", action="store_true")
    parser.add_argument("--output", type=Path, default=ROOT / "benchmarks/results/nonresidue")
    args = parser.parse_args()
    if args.smoke:
        args.bits, args.samples = [16], 3
    args.output.mkdir(parents=True, exist_ok=True)
    inputs = {bits: sample_primes(bits, args.samples, args.seed) for bits in args.bits}
    rows = []
    for bits in args.bits:
        for p in inputs[bits]:
            bound = certified_log_square_bound(p)
            theoretical = math.log(p) ** 2
            for strategy in ("integer", "prime_only", "random"):
                counter = Counter()
                started = time.perf_counter()
                if strategy == "integer":
                    result = least_nonresidue_integer_scan(p, bound, counter)
                elif strategy == "prime_only":
                    result = least_nonresidue_scan(p, bound, counter)
                else:
                    result = least_nonresidue_random(p, random.Random(args.seed + p), 1024, counter)
                elapsed = time.perf_counter() - started
                rows.append({"bits": bits, "p": p, "strategy": strategy, "result": result,
                             "bound": bound, "theoretical": theoretical,
                             "ratio": result / theoretical if strategy != "random" else None,
                             "symbols": counter.symbol_evaluations,
                             "modpows": counter.modular_exponentiations,
                             "candidates": counter.candidates, "seconds": elapsed})
    csv_path = args.output / "summary.csv"
    with csv_path.open("w", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=list(rows[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    summary = []
    for bits in args.bits:
        for strategy in ("integer", "prime_only", "random"):
            group = [r for r in rows if r["bits"] == bits and r["strategy"] == strategy]
            summary.append({"bits": bits, "strategy": strategy, "samples": len(group),
                            "median_value": statistics.median(r["result"] for r in group),
                            "median_symbols": statistics.median(r["symbols"] for r in group),
                            "median_ratio": (statistics.median(r["ratio"] for r in group)
                                             if strategy != "random" else None),
                            "p95_symbols": sorted(r["symbols"] for r in group)[math.ceil(0.95 * len(group)) - 1]})
    cpu = next((line.split(":", 1)[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines()
                if line.startswith("model name")), platform.processor())
    meta = {"command": " ".join(sys.argv), "seed": args.seed,
            "commit": subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip(),
            "git_dirty": bool(subprocess.check_output(["git", "status", "--porcelain"], cwd=ROOT, text=True)),
            "python": platform.python_version(), "sympy": sympy.__version__, "platform": platform.platform(),
            "cpu": cpu, "summary": summary,
            "input_sha256": hashlib.sha256(json.dumps(inputs, sort_keys=True).encode()).hexdigest()}
    (args.output / "meta.json").write_text(json.dumps(meta, indent=2) + "\n")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
