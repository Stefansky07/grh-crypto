"""Basic exact integer tools; no probabilistic primality assumptions."""

from collections.abc import Callable

from .counters import Counter


def mod_pow(base: int, exponent: int, modulus: int, counter: Counter | None = None) -> int:
    if modulus <= 0:
        raise ValueError("modulus must be positive")
    if counter is not None:
        counter.modpow()
    return pow(base, exponent, modulus)


def is_prime_trial(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    divisor = 3
    while divisor * divisor <= n:
        if n % divisor == 0:
            return False
        divisor += 2
    return True


def small_primes(limit: int) -> list[int]:
    if limit < 2:
        return []
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[:2] = b"\x00\x00"
    for p in range(2, int(limit**0.5) + 1):
        if sieve[p]:
            sieve[p * p : limit + 1 : p] = b"\x00" * ((limit - p * p) // p + 1)
    return [i for i, flag in enumerate(sieve) if flag]


def factor_integer_trial(n: int) -> dict[int, int]:
    """Return the exact factorization of a nonnegative integer by trial division."""
    if n < 0:
        raise ValueError("n must be nonnegative")
    factors: dict[int, int] = {}
    for p in small_primes(int(n**0.5) + 1):
        while n % p == 0:
            factors[p] = factors.get(p, 0) + 1
            n //= p
    if n > 1:
        factors[n] = factors.get(n, 0) + 1
    return factors


def factor_integer(n: int, factorizer: Callable[[int], dict[int, int]] | None = None) -> dict[int, int]:
    """Use an exact caller-supplied factorizer when trial division is unsuitable."""
    if factorizer is not None:
        return factorizer(n)
    return factor_integer_trial(n)


def validate_factorization(n: int, factors: dict[int, int]) -> None:
    product = 1
    for prime, exponent in factors.items():
        if exponent <= 0 or not is_prime_trial(prime):
            raise ValueError("invalid factorization entry")
        product *= prime**exponent
    if product != n:
        raise ValueError("factorization does not multiply back to n")
