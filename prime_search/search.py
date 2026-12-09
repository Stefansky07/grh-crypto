"""Search the progression c*N+1 with explicit certificates and cost counters."""

from collections.abc import Callable
from dataclasses import dataclass
from math import gcd
import random

from common import Counter, is_prime_64, small_primes

MAX_64 = 1 << 64


@dataclass(frozen=True)
class SearchResult:
    p: int
    c: int
    strategy: str
    candidates: int
    primality_tests: int


def search_ntt_prime(n: int, bits: int, *, strategy: str = "sequential",
                     max_candidates: int | None = None, seed: int = 2026,
                     prime_certificate: Callable[[int], bool] | None = None,
                     counter: Counter | None = None) -> SearchResult:
    """Find p=c*n+1 of exactly `bits` bits; no interval existence is promised."""
    if not isinstance(n, int) or isinstance(n, bool) or n < 2:
        raise ValueError("n must be an integer at least two")
    if not isinstance(bits, int) or isinstance(bits, bool) or bits < 3:
        raise ValueError("bits must be an integer at least three")
    if strategy not in ("sequential", "sieve", "random"):
        raise ValueError("unknown prime-search strategy")
    if max_candidates is not None and (
            not isinstance(max_candidates, int) or isinstance(max_candidates, bool)
            or max_candidates < 1):
        raise ValueError("max_candidates must be positive")
    low = (1 << (bits - 1)) // n
    high = ((1 << bits) - 1) // n
    if (low * n + 1).bit_length() != bits:
        low += 1
    if (high * n + 1).bit_length() != bits:
        high -= 1
    if low > high:
        raise RuntimeError("prime-search candidate budget exhausted")
    primes = small_primes(1000) if strategy == "sieve" else ()
    rng = random.Random(seed)
    tested = 0
    attempts = 0

    def test(c: int) -> SearchResult | None:
        nonlocal tested, attempts
        attempts += 1
        if counter is not None:
            counter.candidate()
        p = c * n + 1
        if any(p % q == 0 for q in primes if q < p):
            return None
        if p < MAX_64:
            prime = is_prime_64(p, counter)
        else:
            if prime_certificate is None:
                raise ValueError("p >= 2**64 requires a prime certificate")
            prime = prime_certificate(p)
        tested += 1
        if not prime:
            return None
        return SearchResult(p, c, strategy, attempts, tested)

    if strategy == "random":
        for _ in range(max_candidates or (high - low) // 2 + 1):
            result = test(rng.randint(low, high))
            if result is not None:
                return result
    else:
        for c in range(low, high + 1):
            if max_candidates is not None and attempts >= max_candidates:
                break
            result = test(c)
            if result is not None:
                return result
    raise RuntimeError("prime-search candidate budget exhausted")
