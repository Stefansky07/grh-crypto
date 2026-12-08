#!/usr/bin/env python3
"""Compare modular square roots with separate search and root-phase costs."""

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
import sys
import time

import sympy

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

from common import Counter
from common.field import legendre_symbol
from modular_sqrt import cipolla_sqrt, modular_sqrt_atkin, tonelli_shanks_sqrt
from modular_sqrt.algorithms import (
    _cipolla_core,
    _find_cipolla_parameter,
    _find_nonresidue,
    _tonelli_shanks_core,
)


def sample_primes(bits: int, s: int, count: int, seed: int) -> list[int]:
    """Sample primes with exact two-adic valuation s = v2(p - 1)."""
    rng = random.Random(seed + 1000 * bits + s)
    found: set[int] = set()
    if bits - s - 1 < 1:
        raise ValueError("bit width is too small for the requested valuation")
    while len(found) < count:
        width = bits - s
        k = rng.getrandbits(width) | (1 << (width - 1)) | 1
        p = (k << s) + 1
        if p.bit_length() == bits and p not in found and sympy.isprime(p):
            found.add(p)
    return sorted(found)


def algorithms_for(s: int) -> list[str]:
    algorithms = ["tonelli_integer", "tonelli_prime_only", "tonelli_random", "cipolla"]
    if s <= 2:
        algorithms.append("atkin")
    return algorithms


def timed_call(function, *args, **kwargs):
    started = time.perf_counter()
    result = function(*args, **kwargs)
    return result, time.perf_counter() - started


def run_total(p: int, a: int, algorithm: str, seed: int, counter: Counter):
    if algorithm.startswith("tonelli_"):
        strategy = algorithm.removeprefix("tonelli_")
        return tonelli_shanks_sqrt(
            p, a, strategy=strategy, rng=random.Random(seed + p),
            counter=counter, assume_prime=True,
        )
    if algorithm == "cipolla":
        return cipolla_sqrt(p, a, counter=counter, assume_prime=True)
    return modular_sqrt_atkin(p, a, counter=counter, assume_prime=True)


def measure_phases(p: int, a: int, algorithm: str, seed: int):
    """Isolate search costs; the root phase begins with a valid certificate."""
    search, root = Counter(), Counter()
    search_kind = "none"
    started = time.perf_counter()
    if algorithm.startswith("tonelli_"):
        search_kind = "nonresidue"
        z = _find_nonresidue(p, algorithm.removeprefix("tonelli_"),
                             random.Random(seed + p), search)
        search_seconds = time.perf_counter() - started
        started = time.perf_counter()
        result = _tonelli_shanks_core(p, a, z, root)
    elif algorithm == "cipolla":
        search_kind = "cipolla_parameter"
        t = _find_cipolla_parameter(p, a, search)
        search_seconds = time.perf_counter() - started
        started = time.perf_counter()
        result = _cipolla_core(p, a, t, root)
    else:
        search_seconds = None
        started = time.perf_counter()
        result = modular_sqrt_atkin(p, a, counter=root, assume_prime=True)
    return result, search_kind, search, root, search_seconds, time.perf_counter() - started


def row_for(p: int, a: int, algorithm: str, seed: int, bits: int, s: int):
    total = Counter()
    result, seconds = timed_call(run_total, p, a, algorithm, seed, total)
    phased, kind, search, root, search_seconds, root_seconds = measure_phases(
        p, a, algorithm, seed)
    if result != phased or result is None:
        raise AssertionError("inconsistent modular square root phases")
    return {
        "bits": bits, "p": p, "v2": s, "a": a, "algorithm": algorithm,
        "root": result, "seconds": seconds, "root_seconds": root_seconds,
        "search_seconds": search_seconds,
        "search_kind": kind,
        "input_symbols": 0 if algorithm == "atkin" and s == 2 else 1,
        "total_modpows": total.modular_exponentiations,
        "total_symbols": total.symbol_evaluations,
        "total_candidates": total.candidates,
        "search_symbols": search.symbol_evaluations,
        "search_candidates": search.candidates,
        "root_modpows": root.modular_exponentiations,
        "root_symbols": root.symbol_evaluations,
    }


def summarize(rows: list[dict]) -> list[dict]:
    summary = []
    groups = sorted({(r["bits"], r["v2"], r["algorithm"]) for r in rows})
    for bits, s, algorithm in groups:
        group = [r for r in rows if (r["bits"], r["v2"], r["algorithm"])
                 == (bits, s, algorithm)]
        entry = {"bits": bits, "v2": s, "algorithm": algorithm, "samples": len(group)}
        for field in ("seconds", "root_seconds", "total_modpows", "total_symbols",
                      "search_symbols", "search_candidates", "root_modpows"):
            entry[f"median_{field}"] = statistics.median(r[field] for r in group)
        if algorithm != "atkin":
            times = [r["search_seconds"] for r in group]
            entry["median_search_seconds"] = statistics.median(times)
            entry["p95_search_seconds"] = sorted(times)[math.ceil(0.95 * len(times)) - 1]
        else:
            entry["median_search_seconds"] = None
            entry["p95_search_seconds"] = None
        summary.append(entry)
    return summary


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--bits", nargs="+", type=int, default=[16, 32, 64])
    parser.add_argument("--v2", nargs="+", type=int, default=[1, 2, 3, 4])
    parser.add_argument("--samples", type=int, default=20)
    parser.add_argument("--seed", type=int, default=2026)
    parser.add_argument("--smoke", action="store_true")
    parser.add_argument("--output", type=Path,
                        default=ROOT / "benchmarks/results/modular_sqrt")
    args = parser.parse_args()
    if args.samples <= 0:
        parser.error("--samples must be positive")
    if args.smoke:
        args.bits, args.v2, args.samples = [16], [1, 2, 3], 2
    args.output.mkdir(parents=True, exist_ok=True)
    inputs = {(bits, s): sample_primes(bits, s, args.samples, args.seed)
              for bits in args.bits for s in args.v2}
    rows = []
    for (bits, s), primes in inputs.items():
        rng = random.Random(args.seed + 10000 * bits + s)
        for p in primes:
            root_input = rng.randrange(2, p - 1)
            a = root_input * root_input % p
            if a == 0:
                a = 1
            for algorithm in algorithms_for(s):
                rows.append(row_for(p, a, algorithm, args.seed, bits, s))
    fields = list(rows[0])
    with (args.output / "summary.csv").open("w", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=fields, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    summary = summarize(rows)
    cpu = next((line.split(":", 1)[1].strip() for line in
                Path("/proc/cpuinfo").read_text().splitlines()
                if line.startswith("model name")), platform.processor())
    meta = {
        "command": " ".join(sys.argv), "seed": args.seed,
        "commit": subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip(),
        "git_dirty": bool(subprocess.check_output(
            ["git", "status", "--porcelain"], cwd=ROOT, text=True).strip()),
        "python": platform.python_version(), "sympy": sympy.__version__,
        "platform": platform.platform(), "cpu": cpu, "summary": summary,
        "input_sha256": hashlib.sha256(
            json.dumps({f"{b}:{s}": ps for (b, s), ps in inputs.items()},
                       sort_keys=True).encode()).hexdigest(),
    }
    (args.output / "meta.json").write_text(json.dumps(meta, indent=2) + "\n")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
