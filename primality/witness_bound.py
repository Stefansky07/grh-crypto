"""Conditional witness scans whose GRH content is an explicit input predicate."""

from collections.abc import Callable

from common.counters import Counter

from .miller_rabin import (
    FIRST_PRIMES_12,
    WitnessBoundError,
    WitnessScan,
    scan_all_witnesses,
    scan_prime_witnesses,
)


def miller_rabin_with_bound(n: int, bound: int,
                            certificate: Callable[[int, int], bool],
                            counter: Counter | None = None, *,
                            prime_only: bool = False) -> tuple[bool, WitnessScan]:
    """Return False on a witness; return True only when the bound is certified.

    With `prime_only=False`, `certificate(n, bound)` must imply that every
    composite `n` has an integer strong witness at most `bound`. With
    `prime_only=True`, it must instead guarantee a *prime* witness at most
    `bound`. These contracts are not interchangeable. The scan is otherwise
    unconditional, and small primes are decided exactly without the scan.
    """
    if n < 2 or bound < 2:
        raise ValueError("n and bound must be at least 2")
    if counter is not None:
        counter.primality_tests += 1
    if n in FIRST_PRIMES_12:
        return True, WitnessScan(None, 0, 0)
    if certificate is None or not certificate(n, bound):
        raise WitnessBoundError("the supplied witness-bound certificate does not apply")
    scan = scan_prime_witnesses if prime_only else scan_all_witnesses
    result = scan(n, bound, counter)
    if result.witness is not None:
        return False, result
    return True, result
