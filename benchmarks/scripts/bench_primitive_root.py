#!/usr/bin/env python3
"""Compare least-root scans and randomized some-root sampling on prime fields."""

import argparse
import csv
from dataclasses import asdict
import hashlib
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

from common import Counter
from primitive_root import (
    check_candidate, least_primitive_root, make_context,
    sample_primitive_root,
)

FIXED_INPUTS = (
    (2, (), False),
    (41, (2, 5), False),
    (65537, (2,), False),
    (998244353, (2, 7, 17), False),
    (1000000007, (2, 500000003), False),
    (110881, (2, 3, 5, 7, 11), False),
    (161831, (2, 5, 16183), False),
    (129361, (2, 3, 5, 7, 11), False),
    (71761, (2, 3, 5, 13, 23), False),
    (185641, (2, 3, 5, 7, 13, 17), False),
    (18446744073709551557, (2, 11, 137, 547, 5594472617641), False),
    (18446744073709551629, (2, 7, 658812288346769701), True),
    (811656739243220271677, (2, 11, 18446744073709551629), True),
)
STRATEGIES = ("per_factor", "shared_power", "batch")


def sample_primes(bits, count, seed):
    """Generate deterministic inputs; SymPy is used only for preparation."""
    from sympy import factorint, nextprime, primitive_root

    rng = random.Random(seed + bits)
    result = []
    while len(result) < count:
        p = int(nextprime(rng.getrandbits(bits) | (1 << (bits - 1)) | 1))
        factors = tuple(sorted(factorint(p - 1)))
        expected = int(primitive_root(p))
        result.append((p, factors, expected))
    return result


def scan(p, factors, strategy, assume_prime):
    """Time the search, then separately aggregate exact per-candidate costs."""
    counter = Counter()
    certificate = lambda n: n == 18446744073709551629
    started = time.perf_counter()
    result = least_primitive_root(
        p, factors, strategy=strategy, counter=counter, assume_prime=assume_prime,
        factor_primality_certificate=certificate)
    elapsed = time.perf_counter() - started
    context = make_context(
        p, factors, assume_prime=assume_prime,
        factor_primality_certificate=certificate)
    costs = [check_candidate(context, g, strategy=strategy).cost
             for g in range(1, result.value + 1)]
    total = {name: sum(getattr(cost, name) for cost in costs)
             for name in ("invocations", "scalar_exponentiations",
                          "squarings", "multiplications")}
    assert total["invocations"] == counter.modular_exponentiations
    return result, total, elapsed


class RecordingRandom:
    """Record draws and accepted candidates without changing the seeded stream."""

    def __init__(self, seed):
        self.rng = random.Random(seed)
        self.draws = 0
        self.candidates = []

    def randrange(self, start, stop):
        value = self.rng.randrange(start, stop)
        self.draws += 1
        self.candidates.append(value)
        return value


def sample_scan(p, factors, assume_prime, seed):
    """Time a randomized some-root search and aggregate exact check costs."""
    counter = Counter()
    certificate = lambda n: n == 18446744073709551629
    rng = RecordingRandom(seed + p)
    started = time.perf_counter()
    root, check = sample_primitive_root(
        p, factors, rng, max_draws=1024, counter=counter,
        assume_prime=assume_prime, factor_primality_certificate=certificate)
    elapsed = time.perf_counter() - started
    context = make_context(
        p, factors, assume_prime=assume_prime,
        factor_primality_certificate=certificate)
    unique = [1] if p == 2 else list(dict.fromkeys(rng.candidates))
    costs = [check_candidate(context, g).cost for g in unique]
    total = {name: sum(getattr(cost, name) for cost in costs)
             for name in ("invocations", "scalar_exponentiations",
                          "squarings", "multiplications")}
    assert len(unique) == counter.candidates
    assert total["invocations"] == counter.modular_exponentiations
    assert check.primitive
    return root, rng.draws, counter.candidates, total, asdict(check.cost), elapsed


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--bits", nargs="+", type=int, default=[16, 32, 64])
    parser.add_argument("--samples", type=int, default=12)
    parser.add_argument("--seed", type=int, default=2026)
    parser.add_argument("--smoke", action="store_true")
    parser.add_argument("--output", type=Path,
                        default=ROOT / "benchmarks/results/primitive_root")
    args = parser.parse_args()
    if args.smoke:
        args.bits, args.samples = [16], 1
    args.output.mkdir(parents=True, exist_ok=True)
    samples = {bits: sample_primes(bits, args.samples, args.seed)
               for bits in args.bits}
    rows = []
    for p, factors, assume_prime in FIXED_INPUTS:
        for strategy in STRATEGIES:
            result, total, elapsed = scan(p, factors, strategy, assume_prime)
            rows.append({
                "p": p, "bits": p.bit_length(), "prime_factors": factors,
                "r": len(factors), "sample_kind": "fixed", "strategy": strategy,
                "root_kind": "least", "root": result.value,
                "candidates": result.candidates, "draws": "",
                "last_check_cost": json.dumps(asdict(result.last_check.cost),
                                               sort_keys=True),
                "total_invocations": total["invocations"],
                "total_scalar_exponentiations": total["scalar_exponentiations"],
                "total_squarings": total["squarings"],
                "total_multiplications": total["multiplications"],
                "seconds": elapsed,
            })
        root, draws, candidates, total, last_check, elapsed = sample_scan(
            p, factors, assume_prime, args.seed)
        rows.append({
            "p": p, "bits": p.bit_length(), "prime_factors": factors,
            "r": len(factors), "sample_kind": "fixed",
            "strategy": "randomized_per_factor", "root_kind": "some",
            "root": root, "candidates": candidates,
            "draws": draws,
            "last_check_cost": json.dumps(last_check, sort_keys=True),
            "total_invocations": total["invocations"],
            "total_scalar_exponentiations": total["scalar_exponentiations"],
            "total_squarings": total["squarings"],
            "total_multiplications": total["multiplications"],
            "seconds": elapsed,
        })
    for bits, group in samples.items():
        for p, factors, expected in group:
            for strategy in STRATEGIES:
                result, total, elapsed = scan(p, factors, strategy, False)
                assert result.value == expected
                rows.append({
                    "p": p, "bits": bits, "prime_factors": factors,
                    "r": len(factors), "sample_kind": "seeded", "strategy": strategy,
                    "root_kind": "least", "root": result.value, "draws": "",
                    "candidates": result.candidates,
                    "last_check_cost": json.dumps(asdict(result.last_check.cost),
                                                   sort_keys=True),
                    "total_invocations": total["invocations"],
                    "total_scalar_exponentiations": total["scalar_exponentiations"],
                    "total_squarings": total["squarings"],
                    "total_multiplications": total["multiplications"],
                    "seconds": elapsed,
                })
            root, draws, candidates, total, last_check, elapsed = sample_scan(
                p, factors, False, args.seed)
            rows.append({
                "p": p, "bits": bits, "prime_factors": factors,
                "r": len(factors), "sample_kind": "seeded",
                "strategy": "randomized_per_factor", "root_kind": "some",
                "root": root, "candidates": candidates, "draws": draws,
                "last_check_cost": json.dumps(last_check, sort_keys=True),
                "total_invocations": total["invocations"],
                "total_scalar_exponentiations": total["scalar_exponentiations"],
                "total_squarings": total["squarings"],
                "total_multiplications": total["multiplications"],
                "seconds": elapsed,
            })
    with (args.output / "summary.csv").open("w", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=list(rows[0]),
                                lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    cpu = next((line.split(":", 1)[1].strip()
                for line in Path("/proc/cpuinfo").read_text().splitlines()
                if line.startswith("model name")), platform.processor())
    summary = []
    for kind in ("fixed", "seeded"):
        for strategy in (*STRATEGIES, "randomized_per_factor"):
            group = [r for r in rows
                     if r["sample_kind"] == kind and r["strategy"] == strategy]
            if not group:
                continue
            summary.append({
                "sample_kind": kind, "strategy": strategy, "inputs": len(group),
                "median_candidates": statistics.median(r["candidates"] for r in group),
                "max_root": max(r["root"] for r in group),
                "total_draws": sum(r["draws"] for r in group if r["draws"] != ""),
                "total_invocations": sum(r["total_invocations"] for r in group),
                "total_scalar_exponentiations": sum(
                    r["total_scalar_exponentiations"] for r in group),
                "median_seconds": statistics.median(r["seconds"] for r in group),
            })
    meta = {
        "command": " ".join(sys.argv), "seed": args.seed, "smoke": args.smoke,
        "commit": subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip(),
        "git_dirty": bool(subprocess.check_output(
            ["git", "status", "--porcelain"], cwd=ROOT, text=True)),
        "python": platform.python_version(), "platform": platform.platform(),
        "cpu": cpu, "summary": summary, "fixed_inputs": FIXED_INPUTS,
        "input_sha256": hashlib.sha256(json.dumps(
            {"fixed": FIXED_INPUTS, "seeded": samples}, sort_keys=True
        ).encode()).hexdigest(),
        "timing_caveat": "Single-run finite-sample observations, not asymptotics.",
        "randomized_caveat": "Randomized rows return some root, not the least root.",
    }
    (args.output / "meta.json").write_text(json.dumps(meta, indent=2) + "\n")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
