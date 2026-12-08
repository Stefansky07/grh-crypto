"""Deterministic Miller--Rabin for unsigned 64-bit integers."""

from common.counters import Counter


# Sinclair's seven-base set; see Sorenson--Webster (2015).
_BASES = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)
_LIMIT = 1 << 64


def _strong_witness(n: int, odd_part: int, twos: int, base: int,
                    counter: Counter | None) -> bool:
    """Return True when `base` proves compositeness."""
    base %= n
    if base == 0:
        return False
    value = pow(base, odd_part, n)
    if counter is not None:
        counter.modpow()
    if value in (1, n - 1):
        return False
    for _ in range(twos - 1):
        value = value * value % n
        if counter is not None:
            counter.modpow()
        if value == n - 1:
            return False
    return True


def is_prime_64(n: int, counter: Counter | None = None) -> bool:
    """Exact primality test for `0 <= n < 2**64`; reject larger inputs."""
    if n < 0 or n >= _LIMIT:
        raise ValueError("deterministic Miller--Rabin requires 0 <= n < 2**64")
    if counter is not None:
        counter.primality_test()
    if n < 2:
        return False
    for prime in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % prime == 0:
            return n == prime
    odd_part = n - 1
    twos = 0
    while odd_part % 2 == 0:
        odd_part //= 2
        twos += 1
    return not any(_strong_witness(n, odd_part, twos, base, counter)
                   for base in _BASES)
