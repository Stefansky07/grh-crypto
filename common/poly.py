"""Sparse polynomials over a prime field, coefficients ascending by degree."""

from collections.abc import Iterable
from math import isqrt

from common.counters import Counter


def trim(coeffs: Iterable[int], p: int = 2) -> dict[int, int]:
    validate_modulus(p)
    return {i: int(c) % p for i, c in enumerate(coeffs) if int(c) % p}


def to_coeffs(f: dict[int, int], p: int) -> list[int]:
    if p < 2:
        raise ValueError("the field modulus must be at least two")
    degree = max(f, default=-1)
    return [f.get(i, 0) % p for i in range(degree + 1)]


def from_coeffs(coeffs: Iterable[int], p: int) -> dict[int, int]:
    return trim((int(c) % p for c in coeffs), p)


def degree(f: dict[int, int]) -> int:
    return max(f, default=-1)


def is_zero(f: dict[int, int]) -> bool:
    return not f


def add(f: dict[int, int], g: dict[int, int], p: int) -> dict[int, int]:
    validate_modulus(p)
    out = {i: c % p for i, c in f.items() if c % p}
    for i, c in g.items():
        out[i] = (out.get(i, 0) + c) % p
        if out[i] == 0:
            del out[i]
    return out


def neg(f: dict[int, int], p: int) -> dict[int, int]:
    validate_modulus(p)
    return {i: -c % p for i, c in f.items() if c % p}


def sub(f: dict[int, int], g: dict[int, int], p: int) -> dict[int, int]:
    return add(f, neg(g, p), p)


def scale(f: dict[int, int], a: int, p: int) -> dict[int, int]:
    validate_modulus(p)
    a %= p
    return {i: c * a % p for i, c in f.items() if c * a % p}


def mul(f: dict[int, int], g: dict[int, int], p: int) -> dict[int, int]:
    validate_modulus(p)
    out: dict[int, int] = {}
    for i, a in f.items():
        for j, b in g.items():
            out[i + j] = (out.get(i + j, 0) + a * b) % p
    return {i: c for i, c in out.items() if c}


def divmod_poly(f: dict[int, int], g: dict[int, int], p: int) -> tuple[dict[int, int], dict[int, int]]:
    validate_modulus(p)
    g = {i: c % p for i, c in g.items() if c % p}
    if not g:
        raise ZeroDivisionError("polynomial division by zero")
    r = {i: c % p for i, c in f.items() if c % p}
    q: dict[int, int] = {}
    inv = pow(g[max(g)], -1, p)
    while r and max(r) >= max(g):
        shift = max(r) - max(g)
        c = r[max(r)] * inv % p
        q[shift] = c
        for j, b in g.items():
            k = shift + j
            r[k] = (r.get(k, 0) - c * b) % p
            if r[k] == 0:
                del r[k]
    return q, r


def monic(f: dict[int, int], p: int) -> dict[int, int]:
    validate_modulus(p)
    if is_zero(f):
        raise ValueError("the zero polynomial has no monic normalization")
    return scale(f, pow(f[max(f)], -1, p), p)


def derivative(f: dict[int, int], p: int) -> dict[int, int]:
    validate_modulus(p)
    return {i - 1: c * i % p for i, c in f.items() if i > 0 and c * i % p}


def inverse(f: dict[int, int], modulus: dict[int, int], p: int) -> dict[int, int]:
    """Inverse in F_p[x]/(modulus), by the extended Euclidean algorithm."""
    r0, r1 = {i: c % p for i, c in modulus.items() if c % p}, {i: c % p for i, c in f.items() if c % p}
    if not r1:
        raise ZeroDivisionError("zero has no polynomial inverse")
    t0, t1 = {}, {0: 1}
    while r1:
        q, r = divmod_poly(r0, r1, p)
        r0, r1 = r1, r
        t0, t1 = t1, sub(t0, mul(q, t1, p), p)
    if degree(r0) != 0:
        raise ZeroDivisionError("polynomial has no inverse modulo this polynomial")
    return divmod_poly(scale(t0, pow(r0.get(0, 0), -1, p), p), modulus, p)[1]



def gcd(f: dict[int, int], g: dict[int, int], p: int) -> dict[int, int]:
    validate_modulus(p)
    while g:
        _, r = divmod_poly(f, g, p)
        f, g = g, r
    return monic(f, p) if f else {}


def powmod(base: dict[int, int], exponent: int, modulus: dict[int, int], p: int, counter: Counter | None = None) -> dict[int, int]:
    if exponent < 0:
        raise ValueError("a polynomial exponent must be nonnegative")
    if counter is not None:
        counter.modpow()
    if degree(modulus) == 1:
        root = -modulus.get(0, 0) * pow(modulus[1], -1, p) % p
        value = sum(c * pow(root, i, p) for i, c in base.items()) % p
        result = pow(value, exponent, p)
        return {0: result} if result else {}
    out, b = {0: 1}, divmod_poly(base, modulus, p)[1]
    e = exponent
    while e:
        if e & 1:
            out = divmod_poly(mul(out, b, p), modulus, p)[1]
        e >>= 1
        b = divmod_poly(mul(b, b, p), modulus, p)[1]
    return out


def validate_modulus(p: int) -> None:
    if p < 2 or any(p % d == 0 for d in range(2, isqrt(p) + 1)):
        raise ValueError("p must be prime")
