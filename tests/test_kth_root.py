"""Higher-root extraction, complete enumeration, and certificate boundaries."""

import random

import pytest
from sympy import factorint
from sympy.ntheory.residue_ntheory import nthroot_mod

from common import Counter
from kth_root import (all_kth_roots, kth_root, least_q_nonresidue,
                      random_q_nonresidue)


def test_exhaustive_small_fields_against_sympy():
    for p in (3, 5, 7, 13, 17, 19, 31, 41, 97):
        for k in range(1, 21):
            for a in range(p):
                expected = nthroot_mod(a, k, p, True)
                assert all_kth_roots(a, k, p, factorint(p - 1)) == expected
                result = kth_root(a, k, p, factorint(p - 1))
                assert (result.value is None) == (not expected)
                assert result.root_count == len(expected)
                if expected:
                    assert result.value in expected


def test_prime_power_and_mixed_prime_exponents():
    for p, k in ((17, 8), (41, 40), (97, 32), (109, 36), (193, 48), (257, 256)):
        for a in range(p):
            assert all_kth_roots(a, k, p, factorint(p - 1)) == nthroot_mod(a, k, p, True)


def test_random_fields_and_large_exponents():
    rng = random.Random(2026)
    for p in (263, 269, 271, 277, 281, 283, 293, 307, 311, 313):
        for _ in range(10):
            k, a = rng.randrange(1, 4 * p + 5), rng.randrange(p)
            assert all_kth_roots(a, k, p, factorint(p - 1)) == nthroot_mod(a, k, p, True)


def test_zero_full_group_and_negative_residue():
    assert all_kth_roots(0, 12, 13, factorint(12)) == [0]
    assert all_kth_roots(1, 12, 13, factorint(12)) == list(range(1, 13))
    assert all_kth_roots(2, 12, 13, factorint(12)) == []
    assert all_kth_roots(-1, 2, 13, factorint(12)) == [5, 8]
    result = kth_root(2, 12, 13, factorint(12))
    assert result.value is None and result.root_count == 0


def test_random_nonresidue_strategy_and_counter_accounting():
    counter = Counter()
    result = kth_root(3, 4, 13, factorint(12), strategy="random", seed=2026,
                      counter=counter)
    assert result.value in (2, 3, 10, 11)
    assert result.candidates == counter.candidates
    assert result.symbol_evaluations == counter.symbol_evaluations
    assert result.modular_exponentiations == counter.modular_exponentiations
    assert result.corrections == counter.corrections == 2


def test_nonresidue_least_values_and_budget_exhaustion():
    assert least_q_nonresidue(13, 2).value == 2
    assert least_q_nonresidue(7, 3).value == 2
    with pytest.raises(RuntimeError, match="not a nonexistence proof"):
        least_q_nonresidue(7, 2, limit=1)
    class BadRNG:
        def randrange(self, low, high):
            return 1
    with pytest.raises(RuntimeError, match="not a nonexistence proof"):
        random_q_nonresidue(7, 3, BadRNG(), max_trials=1)


@pytest.mark.parametrize("p,k,factors", [
    (9, 2, {2: 3}), (13, 0, factorint(12)), (13, True, factorint(12)),
    (13, 2, {2: 2}), (13, 2, {2: 1, 3: 1}), (13, 2, {4: 1, 3: 1}),
    (13, 2, [(2, 2), (2, 2), (3, 1)]),
])
def test_invalid_context(p, k, factors):
    with pytest.raises(ValueError):
        kth_root(1, k, p, factors)


def test_explicit_large_factor_and_prime_certificates():
    p = (1 << 64) + 13
    factors = {2: 2, (p - 1) // 4: 1}
    # The large factor is composite here; rejection proves the callback is consulted.
    with pytest.raises(ValueError):
        kth_root(1, 2, p, factors, assume_prime=True)
    with pytest.raises(ValueError):
        kth_root(1, 2, p, factors, assume_prime=True,
                 factor_primality_certificate=lambda q: False)


def test_search_budget_is_not_a_no_root_certificate():
    with pytest.raises(RuntimeError, match="not a nonexistence proof"):
        kth_root(2, 2, 7, factorint(6), limit=1)
