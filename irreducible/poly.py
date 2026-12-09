"""Rabin and Ben-Or irreducibility tests and dictionary-order construction."""

import random
from dataclasses import dataclass

from common.counters import Counter
from common.poly import degree, divmod_poly, gcd, monic, powmod, sub, validate_modulus


def factor_degrees(n: int) -> list[int]:
    """Distinct prime factors of a positive integer."""
    out, d = [], 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        out.append(n)
    return out


def rabin_irreducible(f: dict[int, int], p: int, counter: Counter | None = None) -> bool:
    """Rabin's criterion: x^(p^n)=x mod f and gcd(x^(p^(n/r))-x,f)=1."""
    validate_modulus(p)
    n = degree(f)
    if n < 1 or divmod_poly(f, f, p)[1] or max(f) != n:
        raise ValueError("expected a nonzero polynomial")
    if not monic(f, p) == f:
        raise ValueError("Rabin's test requires a monic polynomial")
    x, one = {1: 1}, {0: 1}
    if n == 1:
        return True
    h = powmod(x, p, f, p, counter)
    for i in range(1, n + 1):
        if i > 1:
            h = powmod(h, p, f, p, counter)
        if i < n:
            for r in factor_degrees(n):
                if i == n // r and degree(gcd(sub(h, x, p), f, p)) != 0:
                    return False
    return h == x


def ben_or_irreducible(f: dict[int, int], p: int, counter: Counter | None = None) -> bool:
    """Ben-Or: x^(p^i)-x stays coprime to f for 1 <= i <= floor(n/2)."""
    validate_modulus(p)
    n = degree(f)
    if n < 1 or not monic(f, p) == f:
        raise ValueError("Ben-Or's test requires a nonzero monic polynomial")
    x, h = {1: 1}, {1: 1}
    for _ in range(n // 2):
        h = powmod(h, p, f, p, counter)
        if degree(gcd(sub(h, x, p), f, p)) != 0:
            return False
    return True


def lexicographic_polynomials(n: int, p: int):
    """Yield every monic degree-n polynomial, constant coefficient first."""
    if n < 1:
        raise ValueError("degree must be positive")
    for code in range(p ** n):
        f = {n: 1}
        for i in range(n):
            f[i] = code % p
            code //= p
        yield {i: c for i, c in f.items() if c}


def construct_irreducible(p: int, n: int, counter: Counter | None = None) -> dict[int, int]:
    """First irreducible in dictionary order, using Rabin's exact test."""
    validate_modulus(p)
    if n < 1:
        raise ValueError("degree must be positive")
    for f in lexicographic_polynomials(n, p):
        if counter is not None:
            counter.candidate()
        if rabin_irreducible(f, p, counter):
            return f
    raise AssertionError("an irreducible polynomial of every degree exists")


def random_irreducible(p: int, n: int, rng: random.Random, counter: Counter | None = None) -> dict[int, int]:
    validate_modulus(p)
    if n < 1:
        raise ValueError("degree must be positive")
    for _ in range(10000):
        f = {n: 1, 0: rng.randrange(1, p)}
        f.update({i: rng.randrange(p) for i in range(1, n)})
        f = {i: c for i, c in f.items() if c}
        if counter is not None:
            counter.candidate()
        if rabin_irreducible(f, p, counter):
            return f
    raise RuntimeError("random construction exceeded 10000 trials")
