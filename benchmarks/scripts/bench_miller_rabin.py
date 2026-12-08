#!/usr/bin/env python3
"""Measure deterministic strong-witness scans on a fixed, auditable input set."""

import argparse
import csv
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

from common import Counter, is_prime_64
from primality import (
    FIRST_PRIMES_12,
    LIMIT_64,
    SINCLAIR_64_BASES,
    decompose_mr,
    least_strong_witness,
    miller_rabin_64,
    scan_all_witnesses,
    scan_prime_witnesses,
    strong_probable_prime,
)


FIXED_PSEUDOPRIMES = (
    2047, 1373653, 25326001, 3215031751, 2152302898747,
    3474749660383, 341550071728321, 3825123056546413051,
)


def sample_composites(bits: int, count: int, seed: int) -> list[int]:
    """Sample semiprimes with no factor among the twelve trial primes."""
    from sympy import nextprime

    rng = random.Random(seed + bits)
    composites = []
    while len(composites) < count:
        p_bits, q_bits = (bits + 1) // 2, bits // 2
        p = int(nextprime(rng.getrandbits(p_bits) | (1 << (p_bits - 1)) | 1))
        q = int(nextprime(rng.getrandbits(q_bits) | (1 << (q_bits - 1)) | 1))
        candidate = p * q
        if candidate.bit_length() != bits or candidate >= LIMIT_64:
            continue
        if any(candidate % prime == 0 for prime in FIRST_PRIMES_12):
            continue
        composites.append(candidate)
    return composites


def run_scan(n: int, limit: int, strategy: str) -> tuple[object, Counter, float]:
    counter = Counter()
    scan = scan_all_witnesses if strategy == "integer_bases" else scan_prime_witnesses
    started = time.perf_counter()
    result = scan(n, limit, counter)
    elapsed = time.perf_counter() - started
    return result, counter, elapsed


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--bits", nargs="+", type=int, default=[32, 64])
    parser.add_argument("--samples", type=int, default=60)
    parser.add_argument("--seed", type=int, default=2026)
    parser.add_argument("--smoke", action="store_true")
    parser.add_argument("--output", type=Path, default=ROOT / "benchmarks/results/miller_rabin")
    args = parser.parse_args()
    if args.smoke:
        args.bits, args.samples = [16], 1
    args.output.mkdir(parents=True, exist_ok=True)
    inputs = {bits: sample_composites(bits, args.samples, args.seed) for bits in args.bits}
    fixed_bits = [n.bit_length() for n in FIXED_PSEUDOPRIMES]
    rows = []
    for bits in sorted(set(args.bits + fixed_bits)):
        if bits in args.bits:
            sample = inputs[bits]
        else:
            sample = []
        sample = sample + [n for n in FIXED_PSEUDOPRIMES if n.bit_length() == bits]
        for n in sample:
            d, s = decompose_mr(n)
            bound = max(FIRST_PRIMES_12)
            witness_counter = Counter()
            started = time.perf_counter()
            witness = least_strong_witness(n, witness_counter)
            if n in FIXED_PSEUDOPRIMES:
                bound = witness
            witness_seconds = time.perf_counter() - started
            assert strong_probable_prime(n, witness, witness_counter) is False
            sinclair_counter = Counter()
            started = time.perf_counter()
            sinclair_result = miller_rabin_64(n, bases=SINCLAIR_64_BASES,
                                              counter=sinclair_counter)
            sinclair_seconds = time.perf_counter() - started
            prime_bound_counter = Counter()
            started = time.perf_counter()
            assert miller_rabin_64(n, counter=prime_bound_counter) is False
            prime_bound_seconds = time.perf_counter() - started
            rows.append({
                "bits": bits, "n": n, "d": d, "s": s, "least_witness": witness,
                "scan_bound": bound, "fixed_pseudoprime": n in FIXED_PSEUDOPRIMES,
                "integer_evaluated": None, "prime_evaluated": None,
                "integer_modpows": None, "prime_modpows": None,
                "prime_skipped": None, "witness_scan_seconds": witness_seconds,
                "sinclair_result": sinclair_result,
                "sinclair_modpows": sinclair_counter.modular_exponentiations,
                "sinclair_seconds": sinclair_seconds,
                "prime_bound_modpows": prime_bound_counter.modular_exponentiations,
                "prime_bound_seconds": prime_bound_seconds,
            })
            for strategy in ("integer_bases", "prime_only"):
                result, counter, elapsed = run_scan(n, bound, strategy)
                assert result.witness is not None
                prefix = "integer" if strategy == "integer_bases" else "prime"
                rows[-1][f"{prefix}_evaluated"] = result.evaluated
                rows[-1][f"{prefix}_modpows"] = counter.modular_exponentiations
                rows[-1][f"{prefix}_seconds"] = elapsed
                if strategy == "prime_only":
                    rows[-1]["prime_skipped"] = result.skipped
    fieldnames = [
        "bits", "n", "d", "s", "least_witness", "scan_bound", "fixed_pseudoprime",
        "integer_evaluated", "prime_evaluated", "integer_modpows", "prime_modpows",
        "prime_skipped", "integer_seconds", "prime_seconds",
        "witness_scan_seconds", "sinclair_result", "sinclair_modpows",
        "sinclair_seconds", "prime_bound_modpows", "prime_bound_seconds",
    ]
    csv_path = args.output / "summary.csv"
    with csv_path.open("w", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=fieldnames, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    summary = []
    for bits in sorted(set(args.bits + fixed_bits)):
        group = [row for row in rows if row["bits"] == bits]
        fixed = [row for row in group if row["fixed_pseudoprime"]]
        summary.append({
            "bits": bits, "samples": len(group),
            "median_least_witness": statistics.median(r["least_witness"] for r in group),
            "max_least_witness": max(r["least_witness"] for r in group),
            "witness_above_37": sum(r["least_witness"] > FIRST_PRIMES_12[-1] for r in group),
            "fixed_pseudoprime_witnesses": [r["least_witness"] for r in fixed],
            "integer_median_evaluated": statistics.median(r["integer_evaluated"] for r in group),
            "prime_median_evaluated": statistics.median(r["prime_evaluated"] for r in group),
            "integer_median_modpows": statistics.median(r["integer_modpows"] for r in group),
            "prime_median_modpows": statistics.median(r["prime_modpows"] for r in group),
            "integer_median_seconds": statistics.median(r["integer_seconds"] for r in group),
            "prime_median_seconds": statistics.median(r["prime_seconds"] for r in group),
            "sinclair_median_modpows": statistics.median(r["sinclair_modpows"] for r in group),
            "sinclair_median_seconds": statistics.median(r["sinclair_seconds"] for r in group),
            "prime_bound_median_modpows": statistics.median(r["prime_bound_modpows"] for r in group),
            "prime_bound_median_seconds": statistics.median(r["prime_bound_seconds"] for r in group),
        })
    cpu = next((line.split(":", 1)[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines()
                if line.startswith("model name")), platform.processor())
    meta = {
        "command": " ".join(sys.argv), "seed": args.seed,
        "commit": subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip(),
        "git_dirty": bool(subprocess.check_output(["git", "status", "--porcelain"], cwd=ROOT, text=True)),
        "python": platform.python_version(), "platform": platform.platform(), "cpu": cpu,
        "summary": summary, "sinclair_bases": SINCLAIR_64_BASES,
        "bound_37_bases": FIRST_PRIMES_12, "fixed_pseudoprimes": FIXED_PSEUDOPRIMES,
        "sample_kind": "semiprime_without_twelve_small_prime_factors",
        "input_sha256": hashlib.sha256(json.dumps(
            {"random": inputs, "fixed": FIXED_PSEUDOPRIMES}, sort_keys=True
        ).encode()).hexdigest(),
    }
    (args.output / "meta.json").write_text(json.dumps(meta, indent=2) + "\n")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
