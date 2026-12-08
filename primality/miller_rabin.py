"""Deterministic Miller--Rabin with auditable base-selection strategies."""

from dataclasses import dataclass
from math import ceil, log

from common.counters import Counter
from common.ntheory import small_primes

SINCLAIR_64_BASES = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)


def decompose_mr(n: int) -> tuple[int, int]:
    """Return `(d, s)` with `n - 1 = 2**s * d` and odd `d`."""
    if n < 2:
        raise ValueError("Miller--Rabin requires n >= 2")
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    return d, s


def strong_probable_prime(n: int, base: int, counter: Counter | None = None) -> bool:
    """Return whether `base` passes the strong test; False proves composite."""
    d, s = decompose_mr(n)
    base %= n
    if base == 0:
        return True
    value = pow(base, d, n)
    if counter is not None:
        counter.modpow()
    if value in (1, n - 1):
        return True
    for _ in range(s - 1):
        value = value * value % n
        if counter is not None:
            counter.modpow()
        if value == n - 1:
            return True
    return False


def strong_witness(n: int, base: int, counter: Counter | None = None) -> bool:
    """Return True exactly when `base` proves `n` composite."""
    return not strong_probable_prime(n, base, counter)


FIRST_PRIMES_12 = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
LIMIT_64 = 1 << 64


class WitnessBoundError(ValueError):
    """A finite witness scan cannot certify primality without a bound."""


@dataclass(frozen=True)
class WitnessScan:
    """A divisor or strong witness, or no witness in the effective range."""

    witness: int | None
    evaluated: int
    skipped: int


def bach_bound_integer(n: int) -> int:
    """Natural-log transcript of Bach's bound, not a proof of GRH.

    HAC section 4.7 verifies the natural-log convention. The original Bach
    paper was not accessible, so no original theorem number is asserted.
    """
    if n < 2:
        raise ValueError("the witness bound requires n >= 2")
    return max(3, ceil(2 * log(n) ** 2) + 1)


def scan_prime_witnesses(n: int, limit: int, counter: Counter | None = None) -> WitnessScan:
    """Scan prime candidates below `n`, counting composite integers skipped.

    Zero residues are not strong witnesses. The effective scan bound is
    therefore `min(limit, n - 1)`; a larger caller bound does not change it.
    """
    if n < 2 or limit < 2:
        raise ValueError("n and limit must be at least 2")
    evaluated = 0
    effective_limit = min(limit, n - 1)
    for base in small_primes(effective_limit):
        evaluated += 1
        if n % base == 0 or strong_witness(n, base, counter):
            return WitnessScan(base, evaluated, base - evaluated - 1)
    return WitnessScan(None, evaluated, max(0, effective_limit - 1 - evaluated))


def scan_all_witnesses(n: int, limit: int, counter: Counter | None = None) -> WitnessScan:
    """Scan integer bases in `[2, min(limit, n - 1)]`, including divisors.

    The base `n` has zero residue and is excluded: it is neither a proper
    divisor witness nor a strong witness.
    """
    if n < 2 or limit < 2:
        raise ValueError("n and limit must be at least 2")
    evaluated = 0
    for base in range(2, min(limit, n - 1) + 1):
        evaluated += 1
        if n % base == 0 or strong_witness(n, base, counter):
            return WitnessScan(base, evaluated, 0)
    return WitnessScan(None, evaluated, 0)


def least_strong_witness(n: int, counter: Counter | None = None) -> int:
    """Return the least strong witness for an odd composite below 2**64."""
    if not (3 <= n < LIMIT_64 and n % 2 == 1):
        raise ValueError("least_witness requires an odd n with 3 <= n < 2**64")
    from common.primality import is_prime_64
    if is_prime_64(n):
        raise ValueError("a prime has no strong witness")
    for base in range(2, n):
        if strong_witness(n, base, counter):
            return base
    raise AssertionError("the twelve-prime bound guarantees a witness below 2**64")


def miller_rabin_64(n: int, *, bases: tuple[int, ...] = FIRST_PRIMES_12,
                    counter: Counter | None = None) -> bool:
    """Exact test below 2**64 using the twelve-prime bound by default.

    A custom tuple is only a probable-prime test unless the caller separately
    certifies its deterministic range. `SINCLAIR_64_BASES` is retained as an
    implementation-record comparator, not as this module's proof certificate.
    """
    if not 0 <= n < LIMIT_64:
        raise ValueError("deterministic Miller--Rabin requires 0 <= n < 2**64")
    if counter is not None:
        counter.primality_tests += 1
    if n < 2:
        return False
    for prime in FIRST_PRIMES_12:
        if n % prime == 0:
            return n == prime
    d, s = decompose_mr(n)
    return all(strong_probable_prime(n, base, counter) for base in bases)


def is_prime_grh(n: int, bound: int, *, prime_only: bool = False,
                 counter: Counter | None = None) -> bool:
    """Run a finite scan; a witness is conclusive, exhaustion is not.

    This function deliberately does not return True after an exhausted scan.
    Use `miller_rabin_with_bound` with an explicit external certificate when a
    witness-bound theorem is available. Small primes are decided exactly.
    """
    if n < 2 or bound < 2:
        raise ValueError("n and bound must be at least 2")
    if counter is not None:
        counter.primality_tests += 1
    if n in FIRST_PRIMES_12:
        return True
    scan = scan_prime_witnesses if prime_only else scan_all_witnesses
    result = scan(n, bound, counter)
    if result.witness is not None:
        return False
    raise WitnessBoundError("no witness was found; primality requires the witness bound")
