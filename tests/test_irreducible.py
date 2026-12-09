"""Cross-check irreducibility and deterministic construction against SymPy."""

import random

import pytest
from sympy import Poly, Symbol, primerange
from sympy.polys.domains import GF
from sympy.polys.galoistools import gf_irreducible_p

from common import Counter
from common.poly import add, divmod_poly, gcd, inverse, mul, powmod, sub, to_coeffs
from irreducible import ben_or_irreducible, construct_irreducible, random_irreducible, rabin_irreducible

x = Symbol("x")


@pytest.mark.parametrize("p", [2, 3, 5, 7])
@pytest.mark.parametrize("n", [1, 2, 3, 4, 5])
def test_exhaustive_small_polynomials(p, n):
    polynomials = []
    for code in range(p ** (n + 1)):
        coeffs = [(code // p ** i) % p for i in range(n)] + [1]
        f = {i: c for i, c in enumerate(coeffs) if c}
        expected = bool(gf_irreducible_p(list(reversed(coeffs)), p, GF(p)))
        assert rabin_irreducible(f, p) == expected, (p, coeffs)
        assert ben_or_irreducible(f, p) == expected, (p, coeffs)
        if expected:
            polynomials.append(f)
    assert polynomials


def test_construction_is_first_lexicographic():
    assert to_coeffs(construct_irreducible(2, 4), 2) == [1, 1, 0, 0, 1]
    assert to_coeffs(construct_irreducible(2, 5), 2) == [1, 0, 1, 0, 0, 1]
    assert to_coeffs(construct_irreducible(3, 3), 3) == [1, 2, 0, 1]
    for p, n in [(2, 1), (2, 8), (3, 5), (5, 4), (7, 3)]:
        f = construct_irreducible(p, n)
        assert Poly(to_coeffs(f, p)[::-1], x, modulus=p).is_irreducible


def test_random_and_counter_agree():
    counter = Counter()
    f = random_irreducible(5, 6, random.Random(2026), counter)
    assert rabin_irreducible(f, 5)
    assert ben_or_irreducible(f, 5)
    assert counter.candidates >= 1 and counter.modular_exponentiations > 0


def test_poly_arithmetic_cross_check():
    rng = random.Random(2026)
    for p in [2, 3, 7, 11]:
        for _ in range(30):
            a = {i: rng.randrange(p) for i in range(rng.randrange(1, 8))}
            b = {i: rng.randrange(p) for i in range(rng.randrange(1, 8))}
            sa = Poly(to_coeffs(a, p)[::-1], x, modulus=p)
            sb = Poly(to_coeffs(b, p)[::-1], x, modulus=p)
            def coeffs(poly):
                if poly.is_zero:
                    return []
                return [int(poly.nth(i)) % p for i in range(poly.degree() + 1)]
            assert to_coeffs(add(a, b, p), p) == coeffs(sa + sb)
            assert to_coeffs(mul(a, b, p), p) == coeffs(sa * sb)
            if any(c % p for c in b.values()):
                q, r = divmod_poly(a, b, p)
                sq, sr = divmod(sa, sb)
                assert to_coeffs(q, p) == coeffs(sq)
                assert to_coeffs(r, p) == coeffs(sr)
                assert add(mul(q, b, p), r, p) == {i: c % p for i, c in a.items() if c % p}
            else:
                with pytest.raises(ZeroDivisionError):
                    divmod_poly(a, b, p)


def test_inverse_and_edges():
    assert inverse({1: 1}, {0: 1, 1: 1}, 2) == {0: 1}
    assert inverse({0: 1}, {1: 1, 2: 1}, 3) == {0: 1}
    with pytest.raises(ValueError):
        construct_irreducible(4, 2)
    with pytest.raises(ValueError):
        rabin_irreducible({}, 2)
    with pytest.raises(ValueError):
        rabin_irreducible({0: 1, 1: 2}, 2)
    with pytest.raises(ZeroDivisionError):
        inverse({}, {0: 1, 1: 1}, 3)
