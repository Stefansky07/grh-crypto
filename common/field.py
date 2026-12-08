"""Shared finite-field arithmetic helpers."""

from .counters import Counter
from .ntheory import mod_pow


def legendre_symbol(a: int, p: int, counter: Counter | None = None) -> int:
    if p == 2:
        return a % 2
    value = mod_pow(a % p, (p - 1) // 2, p, counter)
    if counter is not None:
        counter.symbol()
    return -1 if value == p - 1 else value


def jacobi_symbol(a: int, n: int, counter: Counter | None = None) -> int:
    if n <= 0 or n % 2 == 0:
        raise ValueError("Jacobi denominator must be positive and odd")
    a %= n
    result = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                result = -result
        a, n = n, a
        if a % 4 == n % 4 == 3:
            result = -result
        a %= n
    if counter is not None:
        counter.symbol()
    return result if n == 1 else 0
