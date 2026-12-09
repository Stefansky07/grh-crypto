"""Verify root-induced isomorphisms by addition, multiplication, and inverses."""

import random

import pytest
from sympy import Poly, Symbol, factor_list, primerange

from common import Counter
from common.poly import add, divmod_poly, from_coeffs, inverse, mul
from field_iso import evaluate, find_root, isomorphism
from irreducible import random_irreducible

x = Symbol("x")


def sparse(poly, p):
    if poly.is_zero:
        return {}
    return {i: int(poly.nth(i)) % p for i in range(poly.degree() + 1) if int(poly.nth(i)) % p}


def test_exhaustive_small_pairs():
    checked = 0
    for p in primerange(2, 6):
        for n in range(1, 4):
            polys = []
            for code in range(p ** n):
                coeffs = [(code // p ** i) % p for i in range(n)] + [1]
                if coeffs[0] == 0:
                    continue
                f = from_coeffs(coeffs, p)
                poly = Poly(coeffs[::-1], x, modulus=p)
                if len(factor_list(poly, modulus=p)[1]) == 1:
                    expected_degree = factor_list(poly, modulus=p)[1][0][0].degree()
                    if expected_degree == n:
                        polys.append(f)
            for i, f in enumerate(polys):
                for g in polys[i:]:
                    iso = isomorphism(f, g, p)
                    assert iso.apply({1: 1}) == divmod_poly(iso.source_root, g, p)[1]
                    assert iso.apply({0: 1}) == {0: 1}
                    assert iso.apply(add({0: 1, 1: 2}, {1: 1, 2: 1}, p)) == add(
                        iso.apply({0: 1, 1: 2}), iso.apply({1: 1, 2: 1}), p
                    )
                    assert iso.apply(mul({0: 1, 1: 2}, {1: 1, 2: 1}, p)) == divmod_poly(
                        mul(iso.apply({0: 1, 1: 2}), iso.apply({1: 1, 2: 1}), p), g, p
                    )[1]
                    assert iso.inverse(iso.apply({0: 1})) == {0: 1}
                    if n > 1:
                        assert iso.inverse(iso.apply({1: 1})) == {1: 1}
                        assert iso.apply(iso.inverse({1: 1})) == {1: 1}
                    else:
                        # Generator coordinates are scalars, not field identities.
                        assert iso.inverse(iso.apply({1: 1})) == divmod_poly({1: 1}, f, p)[1]
                        assert iso.apply(iso.inverse({1: 1})) == divmod_poly({1: 1}, g, p)[1]
                    checked += 1
    assert checked >= 100


def test_inverses_and_seeded_fields():
    rng = random.Random(2026)
    for p in [2, 3, 5, 7, 11]:
        for n in [1, 2, 3, 4]:
            f = random_irreducible(p, n, random.Random(2026 + n))
            candidates = [random_irreducible(p, n, random.Random(2026 + k)) for k in range(8)]
            g = next((h for h in candidates if h != f), None)
            if g is None:
                continue
            iso = isomorphism(f, g, p)
            for _ in range(20):
                # In degree one, test scalar representatives of the prime field.
                a = {i: rng.randrange(p) for i in range(1 if n == 1 else n)}
                b = {i: rng.randrange(p) for i in range(1 if n == 1 else n)}
                assert iso.apply(add(a, b, p)) == divmod_poly(
                    add(iso.apply(a), iso.apply(b), p), g, p
                )[1]
                assert iso.apply(mul(a, b, p)) == divmod_poly(
                    mul(iso.apply(a), iso.apply(b), p), g, p
                )[1]
                if any(a.values()):
                    inv = inverse(a, f, p)
                    assert iso.apply(inv) == inverse(iso.apply(a), g, p)
                    assert iso.apply(inverse(a, f, p)) == iso.apply(inv)
                assert iso.inverse(iso.apply(a)) == divmod_poly(a, f, p)[1]
                assert iso.apply(iso.inverse(a)) == divmod_poly(a, g, p)[1]


def test_invalid_inputs_and_counter():
    a = from_coeffs([1, 1, 1], 2)
    b = from_coeffs([1, 1, 1, 1], 2)
    c = from_coeffs([1, 0, 1, 1], 2)
    counter = Counter()
    root = find_root(c, c, 2, counter)
    assert evaluate(c, root, c, 2) == {}
    assert counter.candidates > 0
    with pytest.raises(ValueError):
        isomorphism(a, b, 2)
    with pytest.raises(ValueError):
        isomorphism(a, a, 4)
    with pytest.raises(ValueError):
        isomorphism(a, from_coeffs([1, 0, 1, 1], 2), 2)
