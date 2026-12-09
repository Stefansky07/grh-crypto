"""Square-free, distinct-degree, and equal-degree factorization over F_p."""

import random
from collections.abc import Iterable

from common.counters import Counter
from common.poly import add, degree, derivative, divmod_poly, gcd, monic, powmod, sub, validate_modulus

Poly = dict[int, int]
Factor = tuple[Poly, int]


def pth_root(f: Poly, p: int) -> Poly:
    """Return the p-th root of a polynomial whose support is p-divisible."""
    if any(i % p for i in f):
        raise ValueError("polynomial is not a p-th power")
    return {i // p: c for i, c in f.items()}


def square_free(f: Poly, p: int, counter: Counter | None = None) -> list[Factor]:
    """Factor a monic polynomial into (square-free factor, multiplicity)."""
    validate_modulus(p)
    f = monic(f, p)
    if degree(f) < 0:
        raise ValueError("the zero polynomial has no factorization")
    if degree(f) == 0:
        return []
    c = gcd(f, derivative(f, p), p)
    w = divmod_poly(f, c, p)[0]
    i, out = 1, []
    while degree(w) > 0:
        y = gcd(w, c, p)
        z = divmod_poly(w, y, p)[0]
        if degree(z) > 0:
            out.append((monic(z, p), i))
        w = y
        c = divmod_poly(c, y, p)[0]
        i += 1
    if degree(c) > 0:
        root = pth_root(c, p)
        out.extend((h, p * k) for h, k in square_free(root, p, counter))
    return sorted(out, key=lambda item: item[1])


def factor_with_multiplicity(f: Poly, p: int, rng: random.Random | None = None,
                             counter: Counter | None = None) -> list[Factor]:
    """Complete factorization including each irreducible's multiplicity."""
    out = []
    for sf, multiplicity in square_free(f, p, counter):
        for h in factor_square_free(sf, p, rng, counter):
            out.append((h, multiplicity))
    return sorted(out, key=lambda item: (item[1], degree(item[0]), sorted(item[0].items())))


def distinct_degree(f: Poly, p: int, counter: Counter | None = None) -> list[tuple[Poly, int]]:
    """Split a square-free monic polynomial into products of degree-d factors."""
    validate_modulus(p)
    f = monic(f, p)
    x, remaining, d, out = {1: 1}, f, 1, []
    if degree(f) < 1:
        return out
    h = {1: 1}
    while degree(remaining) >= 2 * d:
        h = powmod(h, p, remaining, p, counter)
        g = gcd(sub(h, x, p), remaining, p)
        if degree(g) > 0:
            out.append((g, d))
            remaining = divmod_poly(remaining, g, p)[0]
            h = divmod_poly(h, remaining, p)[1]
        d += 1
    if degree(remaining) > 0:
        out.append((remaining, degree(remaining)))
    return out


def _trace(h: Poly, f: Poly, p: int, d: int, counter: Counter | None) -> Poly:
    """Compute h + h**p + ... + h**(p**(d-1)) in the equal-degree quotient."""
    out, power = {}, h
    for _ in range(d):
        out = add(out, power, p)
        power = powmod(power, p, f, p, counter)
    return out


def _candidates(f: Poly, p: int) -> Iterable[Poly]:
    """Deterministic exhaustive enumeration of polynomials of degree < deg(f)."""
    for code in range(p ** degree(f)):
        yield {i: (code // p ** i) % p for i in range(degree(f)) if (code // p ** i) % p}


def _edf(f: Poly, p: int, d: int, rng: random.Random | None, counter: Counter | None) -> list[Poly]:
    out: list[Poly] = []
    pending = [f]
    while pending:
        g = pending.pop()
        if degree(g) == d:
            out.append(g)
            continue
        pool = (_candidates(g, p) if rng is None else
                ({i: rng.randrange(p) for i in range(degree(g))} for _ in iter(int, 1)))
        for h in pool:
            if counter is not None:
                counter.candidate()
            trace = _trace(h, g, p, d, counter)
            a = gcd(sub(trace, {0: 1}, p), g, p)
            if 0 < degree(a) < degree(g):
                b = divmod_poly(g, a, p)[0]
                pending.extend([monic(a, p), monic(b, p)])
                break
        else:
            raise RuntimeError("equal-degree splitting exhausted all candidates")
    return out


def equal_degree(f: Poly, p: int, d: int, rng: random.Random | None = None,
                 counter: Counter | None = None) -> list[Poly]:
    """Cantor-Zassenhaus; rng=None gives exhaustive deterministic splitting."""
    validate_modulus(p)
    f = monic(f, p)
    if degree(f) < 1:
        raise ValueError("equal-degree factorization requires positive degree")
    if d < 1 or degree(f) % d:
        raise ValueError("d must divide the polynomial degree")
    if gcd(f, derivative(f, p), p) != {0: 1}:
        raise ValueError("equal-degree factorization requires a square-free input")
    if degree(f) == d:
        return [f]
    return _edf(f, p, d, rng, counter)


def factor_square_free(f: Poly, p: int, rng: random.Random | None = None,
                       counter: Counter | None = None) -> list[Poly]:
    """Complete factorization: SFF, then DDF, then EDF for each degree."""
    out = []
    for sf, _ in square_free(f, p, counter):
        for product, d in distinct_degree(sf, p, counter):
            out.extend(equal_degree(product, p, d, rng, counter))
    return sorted(out, key=lambda h: (degree(h), sorted(h.items())))
