"""Cross-check SFF/DDF/EDF and reconstruction against SymPy."""

import random

import pytest
from sympy import Poly, Symbol, factor_list, primerange
from sympy.polys.domains import GF

from common import Counter
from common.poly import degree, from_coeffs, monic, mul, to_coeffs
from poly_factor import distinct_degree, equal_degree, factor_square_free, factor_with_multiplicity, square_free

x = Symbol("x")


def sparse(poly, p):
    if poly.is_zero:
        return {}
    return {i: int(poly.nth(i)) % p for i in range(poly.degree() + 1) if int(poly.nth(i)) % p}


def reconstructed(factors, p):
    out = {0: 1}
    for f in factors:
        out = mul(out, f, p)
    return out


def canonical(f, p):
    return tuple(to_coeffs(monic(f, p), p))


def test_exhaustive_small_factorization():
    for p in primerange(2, 8):
        for n in range(1, 7 if p < 7 else 6):
            for code in range(p ** n):
                coeffs = [(code // p ** i) % p for i in range(n)] + [1]
                if coeffs[0] == 0:
                    continue
                f = {i: c for i, c in enumerate(coeffs) if c}
                expected = factor_list(Poly(coeffs[::-1], x, modulus=p))[1]
                actual = factor_with_multiplicity(f, p)
                assert sorted((canonical(h, p), k) for h, k in actual) == sorted(
                    (canonical(sparse(h, p), p), k) for h, k in expected
                ), (p, coeffs)
                assert reconstructed([h for h, k in actual for _ in range(k)], p) == f


def test_square_free_multiplicities():
    p = 2
    factors = [({0: 1, 1: 1}, 1), ({0: 1, 1: 1, 2: 1}, 2), ({0: 1, 1: 1, 3: 1}, 3)]
    f = {0: 1}
    for h, k in factors:
        for _ in range(k):
            f = mul(f, h, p)
    sf = square_free(f, p)
    assert sorted((canonical(h, p), k) for h, k in sf) == sorted(
        (canonical(h, p), k) for h, k in factors
    )
    for h, k in sf:
        assert square_free(h, p) == [(h, 1)]


def test_ddf_and_edf_degrees():
    p = 3
    a = from_coeffs([2, 1, 1], p)   # x^2 + x + 2
    b = from_coeffs([1, 0, 1], p)   # x^2 + 1
    c = from_coeffs([1, 2, 0, 1], p) # x^3 + 2x + 1
    f = mul(mul(a, b, p), c, p)
    ddf = distinct_degree(f, p)
    assert sorted((degree(h), d) for h, d in ddf) == [(3, 3), (4, 2)]
    product, d = next((h, d) for h, d in ddf if d == 2)
    assert sorted(canonical(h, p) for h in equal_degree(product, p, d)) == sorted(
        [canonical(a, p), canonical(b, p)]
    )


def test_deterministic_and_random_agree():
    rng = random.Random(2026)
    for p in [2, 3, 5, 7, 11]:
        for n in [2, 3, 4, 6, 8, 12]:
            coeffs = [rng.randrange(p) for _ in range(n)] + [1]
            coeffs[0] = 1
            f = from_coeffs(coeffs, p)
            det = factor_with_multiplicity(f, p)
            rand = factor_with_multiplicity(f, p, random.Random(2026))
            key = lambda item: (canonical(item[0], p), item[1])
            assert sorted(map(key, det)) == sorted(map(key, rand))
            assert reconstructed(
                [h for h, k in rand for _ in range(k)], p
            ) == f


def test_counter_and_edges():
    counter = Counter()
    a = from_coeffs([2, 1, 1], 3)
    b = from_coeffs([1, 0, 1], 3)
    f = mul(a, b, 3)
    equal_degree(f, 3, 2, random.Random(2026), counter)
    assert counter.modular_exponentiations > 0 and counter.candidates > 0
    with pytest.raises(ValueError):
        equal_degree(f, 3, 3)
    with pytest.raises(RuntimeError):
        equal_degree(f, 3, 1)  # caller violated equal-degree precondition
    with pytest.raises(ValueError):
        equal_degree({0: 1, 4: 1}, 2, 2)  # not square-free
    assert square_free({0: 1}, 2) == []
    with pytest.raises(ValueError):
        square_free({}, 2)
