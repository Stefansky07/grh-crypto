"""Validated prime-field inputs for exact-order subgroup construction."""

from collections.abc import Callable, Iterable
from dataclasses import dataclass
from math import prod

from common import is_prime_64
from primitive_root.context import MAX_64, validate_prime


@dataclass(frozen=True)
class SubgroupContext:
    p: int
    order: int
    prime_factors: tuple[int, ...]
    exponents: tuple[int, ...]
    primitive_exponent: int
    complete_prime_factors: tuple[int, ...] | None
    assume_prime: bool
    factor_primality_certificate: Callable[[int], bool] | None


def _certified_factor_prime(factor: int, certificate) -> bool:
    if factor < MAX_64:
        return is_prime_64(factor)
    return certificate is not None and bool(certificate(factor))


def _factorization(number: int, supplied: Iterable[int], certificate) -> tuple[int, ...]:
    factors = tuple(supplied)
    if len(set(factors)) != len(factors):
        raise ValueError("prime factors must be distinct")
    if any(factor < 2 for factor in factors):
        raise ValueError("prime factors must be at least two")
    for factor in factors:
        if not _certified_factor_prime(factor, certificate):
            raise ValueError("prime factors must be certified prime")
    remaining = number
    for factor in sorted(factors):
        if remaining % factor:
            raise ValueError("invalid prime factor")
        while remaining % factor == 0:
            remaining //= factor
    if remaining != 1:
        raise ValueError("prime factors are incomplete")
    return tuple(sorted(factors))


def make_subgroup_context(
    p: int,
    order: int,
    prime_factors: Iterable[int],
    *,
    complete_prime_factors: Iterable[int] | None = None,
    assume_prime: bool = False,
    factor_primality_certificate: Callable[[int], bool] | None = None,
) -> SubgroupContext:
    """Validate p prime, d | p-1, and the complete prime factors of d.

    Direct search needs only the factorization of d. The primitive-root route
    additionally needs `complete_prime_factors` of p-1; validate that list with
    `validate_complete_prime_factors` before calling that route.
    """
    validate_prime(p, assume_prime)
    if not isinstance(order, int) or isinstance(order, bool) or order < 1:
        raise ValueError("order must be a positive integer")
    if (p - 1) % order:
        raise ValueError("order must divide p-1")
    factors = _factorization(order, prime_factors, factor_primality_certificate)
    complete = None
    if complete_prime_factors is not None:
        complete = _factorization(
            p - 1, complete_prime_factors, factor_primality_certificate)
    return SubgroupContext(
        p, order, factors, tuple(order // factor for factor in factors),
        (p - 1) // order, complete, assume_prime, factor_primality_certificate)


def radical(factors: Iterable[int]) -> int:
    """Return the product of distinct prime factors (one for an empty list)."""
    return prod(factors)
