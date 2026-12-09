"""Public-API checks for local nonresidues, digit bounds, and composite lifts."""

from itertools import permutations

import pytest
from sympy import factorint, n_order, primerange
from sympy.ntheory.residue_ntheory import nthroot_mod

from common import Counter
from kth_root import all_kth_roots, kth_root, least_q_nonresidue


def test_every_fiber_and_exponent_class_through_47():
    for p in primerange(2, 48):
        factors = factorint(p - 1)
        for k in range(1, p):
            fibers = [[] for _ in range(p)]
            for x in range(p):
                fibers[pow(x, k, p)].append(x)
            for a, expected in enumerate(fibers):
                assert all_kth_roots(a, k, p, factors) == expected


def test_nonprimitive_witness_and_tight_budget():
    # The first nonresidue has order 8 in a group of order 40.
    r = kth_root(25, 4, 41, {2: 3, 5: 1}, limit=3)
    assert r.nonresidues == ((2, 3),) and n_order(3, 41) == 8
    assert r.candidates == r.symbol_evaluations == 3
    assert all_kth_roots(25, 4, 41, {2: 3, 5: 1}, limit=3) == [6, 13, 28, 35]
    with pytest.raises(RuntimeError, match="bound exhausted"):
        kth_root(25, 4, 41, {2: 3, 5: 1}, limit=2)
    assert kth_root(3, 4, 41, {2: 3, 5: 1}, limit=1).root_count == 0
    assert kth_root(19, 3, 41, {2: 3, 5: 1}, limit=1).candidates == 0


@pytest.mark.parametrize("p,q,v,e", [(52489, 3, 8, 3), (30909031, 101, 3, 1)])
def test_extreme_and_internal_zero_digits_against_sympy(p, q, v, e):
    c = least_q_nonresidue(p, q).value
    Q, h = q ** e, v - e
    for t in (0, 1, q ** (h - 1), q ** h - 1):
        a = pow(c, Q * t, p)
        assert all_kth_roots(a, Q, p, factorint(p - 1)) == nthroot_mod(a, Q, p, True)


def test_dense_94_digit_logarithm():
    # A Proth prime. The previous order-2**95 BSGS table cannot fit in memory.
    p = 57 * 2 ** 96 + 1
    factors = {2: 96, 3: 1, 19: 1}
    c = least_q_nonresidue(p, 2, assume_prime=True).value
    assert pow(c, (p - 1) // 2, p) == p - 1
    x = pow(c, 2 ** 94 - 1, p)
    a = pow(x, 4, p)
    costs = Counter()
    roots = all_kth_roots(a, 4, p, factors, assume_prime=True, counter=costs)
    unity = pow(c, (p - 1) // 4, p)
    assert roots == sorted(x * pow(unity, i, p) % p for i in range(4))
    assert costs.corrections == 2
    assert costs.field_multiplications <= 2 * 94 + 10


def test_all_orders_of_three_prime_power_lifts():
    p, k = 1801, 420
    a = pow(11, k, p)
    expected = nthroot_mod(a, k, p, True)
    assert len(expected) == 60
    for factors in permutations([(2, 3), (3, 2), (5, 2)]):
        assert all_kth_roots(a, k, p, factors, strategy="random", seed=73) == expected


def test_huge_exponent_and_saturated_valuation():
    p = 97
    k = 32 + (p - 1) * (1 << 4096)
    expected = nthroot_mod(35, 32, p, True)
    assert len(expected) == 32
    assert all_kth_roots(35 - 17 * p, k, p, {2: 5, 3: 1}) == expected
