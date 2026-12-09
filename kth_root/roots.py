"""One or all k-th roots over a prime field with factored group order."""

from dataclasses import dataclass
from math import gcd
import random

from common import Counter
from .amm import modpow, multiply, prime_power_root
from .nonresidue import (least_q_nonresidue, random_q_nonresidue,
                         validate_factorization, validate_prime)


@dataclass(frozen=True)
class RootResult:
    value: int | None
    root_count: int
    nonresidues: tuple[tuple[int, int], ...]
    candidates: int
    symbol_evaluations: int
    modular_exponentiations: int
    corrections: int


def kth_root(a: int, k: int, p: int, prime_factors, *,
             strategy: str = "sequential", limit: int | None = None,
             max_trials: int = 1024, seed: int = 2026,
             assume_prime: bool = False,
             factor_primality_certificate=None,
             counter: Counter | None = None) -> RootResult:
    """Return a root and the exact fiber size. Search exhaustion raises."""
    if strategy not in ("sequential", "random"):
        raise ValueError("strategy must be sequential or random")
    if not isinstance(p, int) or isinstance(p, bool) or p < 2:
        raise ValueError("p must be prime")
    if p != 2:
        validate_prime(p, assume_prime)
    if not isinstance(k, int) or isinstance(k, bool) or k < 1:
        raise ValueError("k must be a positive integer")
    if not isinstance(a, int) or isinstance(a, bool):
        raise ValueError("a must be an integer")
    n = p - 1
    factors = validate_factorization(n, prime_factors,
                                     certificate=factor_primality_certificate)
    counter = Counter() if counter is None else counter
    witnesses = []

    def result(value, count):
        return RootResult(value, count, tuple(witnesses), counter.candidates,
                          counter.symbol_evaluations, counter.modular_exponentiations,
                          counter.corrections)

    a %= p
    if not a:
        return result(0, 1)
    k %= n
    if not k:
        return result(1, n) if a == 1 else result(None, 0)

    d = gcd(k, n)
    if modpow(a, n // d, p, counter) != 1:
        return result(None, 0)

    r = a
    remaining = d
    rng = random.Random(seed) if strategy == "random" else None
    for q, valuation in factors.items():
        if remaining % q:
            continue
        e = 0
        while remaining % q == 0:
            remaining //= q
            e += 1
        options = dict(counter=counter, assume_prime=True,
                       factor_primality_certificate=factor_primality_certificate)
        if rng is None:
            c = least_q_nonresidue(p, q, limit=limit, **options).value
        else:
            c = random_q_nonresidue(p, q, rng, max_trials=max_trials, **options).value
        witnesses.append((q, c))
        r = prime_power_root(r, q, e, valuation, c, p, counter)

    s = pow(k // d, -1, n // d)
    return result(modpow(r, s, p, counter), d)


def all_kth_roots(a: int, k: int, p: int, prime_factors, **kwargs) -> list[int]:
    """Enumerate the sorted coset of the kernel of the k-th power map."""
    counter = kwargs.pop("counter", None)
    counter = Counter() if counter is None else counter
    result = kth_root(a, k, p, prime_factors, counter=counter, **kwargs)
    if result.value is None:
        return []
    d = result.root_count
    if d == 1:
        return [result.value]
    if d == p - 1:
        return list(range(1, p))

    remaining = d
    generator = 1
    for q, c in result.nonresidues:
        power = 1
        while remaining % q == 0:
            remaining //= q
            power *= q
        component = modpow(c, (p - 1) // power, p, counter)
        generator = multiply(generator, component, p, counter)
    roots = [result.value]
    for _ in range(d - 1):
        roots.append(multiply(roots[-1], generator, p, counter))
    return sorted(roots)
