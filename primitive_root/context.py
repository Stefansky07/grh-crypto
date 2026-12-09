"""Validated prime-field and complete-factorization contexts."""

from collections.abc import Callable, Iterable
from dataclasses import dataclass
from math import prod

from common import is_prime_64

MAX_64 = 1 << 64


@dataclass(frozen=True)
class PrimitiveRootContext:
    p: int
    prime_factors: tuple[int, ...]
    exponents: tuple[int, ...]
    radical: int


def validate_prime(p: int, assume_prime: bool) -> None:
    """Require two or an odd prime, with an explicit certificate above 2**64."""
    if p < 2 or p != 2 and p % 2 == 0:
        raise ValueError("p must be two or an odd prime")
    if not assume_prime:
        if p >= MAX_64:
            raise ValueError("for p >= 2**64 supply assume_prime=True with a prime certificate")
        if not is_prime_64(p):
            raise ValueError("p must be prime")


def _certified_factor_prime(factor: int, certificate: Callable[[int], bool] | None) -> bool:
    if factor < MAX_64:
        return is_prime_64(factor)
    return certificate is not None and certificate(factor)


def make_context(
    p: int,
    prime_factors: Iterable[int],
    *,
    assume_prime: bool = False,
    factor_primality_certificate: Callable[[int], bool] | None = None,
) -> PrimitiveRootContext:
    """Validate the complete set of distinct prime factors of p-1.

    Factors below 2**64 are checked exactly. For a larger factor, the caller
    must supply a primality certificate callback. `assume_prime` certifies p,
    not its factorization.
    """
    validate_prime(p, assume_prime)
    factors = tuple(prime_factors)
    if p == 2:
        if factors:
            raise ValueError("p-1 has no prime factors when p=2")
        return PrimitiveRootContext(p, (), (), 1)
    remaining = p - 1
    seen: set[int] = set()
    for factor in factors:
        if factor in seen:
            raise ValueError("prime factors must be distinct")
        if not _certified_factor_prime(factor, factor_primality_certificate):
            raise ValueError("prime factors must be certified prime")
        if remaining % factor:
            raise ValueError("invalid prime factor for p-1")
        while remaining % factor == 0:
            remaining //= factor
        seen.add(factor)
    if remaining != 1:
        raise ValueError("the prime factors of p-1 are incomplete")
    ordered = tuple(sorted(factors))
    return PrimitiveRootContext(
        p,
        ordered,
        tuple((p - 1) // factor for factor in ordered),
        prod(ordered),
    )
