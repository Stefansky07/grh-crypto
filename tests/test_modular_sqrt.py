"""Correctness and edge-case tests for modular square roots."""

import random

import pytest
from hypothesis import given, settings, strategies as st
from sympy import primerange
from sympy.ntheory.residue_ntheory import sqrt_mod

from common import Counter
from modular_sqrt import (
    cipolla_sqrt,
    modular_sqrt,
    modular_sqrt_atkin,
    solve_sqrt,
    tonelli_shanks_sqrt,
)


def roots_by_exhaustion(p: int, a: int) -> list[int]:
    return [x for x in range(p) if x * x % p == a]


@pytest.mark.parametrize("p", list(primerange(3, 500)))
def test_against_exhaustion(p: int) -> None:
    for a in range(p):
        expected = roots_by_exhaustion(p, a)
        canonical = min(expected) if expected else None
        assert tonelli_shanks_sqrt(p, a) == canonical
        assert cipolla_sqrt(p, a) == canonical
        assert modular_sqrt(p, a, cipolla=True) == canonical
        if p % 4 == 3 or p % 8 == 5:
            assert modular_sqrt_atkin(p, a) == canonical


@pytest.mark.parametrize("p,a", [(3, 0), (5, 0), (41, 4), (41, 38), (97, 5),
                                  (193, 9), (65537, 256), (17, 4), (13, 4)])
def test_against_sympy(p: int, a: int) -> None:
    expected = sqrt_mod(a, p, all_roots=True)
    assert tonelli_shanks_sqrt(p, a) == (min(expected) if expected else None)


def test_zero_and_invalid_inputs() -> None:
    assert tonelli_shanks_sqrt(7, 0) == 0
    assert tonelli_shanks_sqrt(7, 3) is None
    assert tonelli_shanks_sqrt(7, 7) == 0
    for p, a in [(2, 1), (9, 1), (7, -1), (7, 8)]:
        with pytest.raises(ValueError):
            tonelli_shanks_sqrt(p, a)
    for z in [1, 7, -1]:
        with pytest.raises(ValueError):
            tonelli_shanks_sqrt(7, 3, nonresidue=z)


def test_supplied_nonresidue_is_certified_once() -> None:
    counter = Counter()
    assert tonelli_shanks_sqrt(41, 4, nonresidue=3, counter=counter) == 2
    assert counter.candidates == 1
    assert counter.symbol_evaluations == 2


def test_invalid_certificates_are_rejected() -> None:
    with pytest.raises(ValueError, match="certificate"):
        tonelli_shanks_sqrt(41, 4, nonresidue=2)
    with pytest.raises(ValueError, match="certificate"):
        cipolla_sqrt(41, 25, parameter=0)


def test_counting() -> None:
    prime_only, integer = Counter(), Counter()
    assert modular_sqrt(1009, 4, strategy="prime_only", counter=prime_only) == 2
    assert modular_sqrt(1009, 4, strategy="integer", counter=integer) == 2
    assert prime_only.symbol_evaluations < integer.symbol_evaluations


def test_cipolla_parity_and_symbol_cost() -> None:
    x, y = cipolla_sqrt(41, 25, return_b=True)
    assert x * x % 41 == 25
    assert y == 0
    assert cipolla_sqrt(7, 4) == 2
    assert cipolla_sqrt(41, 3) is None


def test_shortcuts_do_not_search_for_nonresidue() -> None:
    for p in (7, 13, 29, 37):
        counter = Counter()
        assert modular_sqrt(p, 4, counter=counter) == 2
        assert counter.candidates == 0


def test_invalid_dispatch() -> None:
    with pytest.raises(ValueError):
        solve_sqrt(17, 4, algorithm="unknown")
    with pytest.raises(ValueError):
        modular_sqrt_atkin(17, 4)
    with pytest.raises(ValueError):
        modular_sqrt(17, 4, strategy="unknown")


@given(st.sampled_from([p for p in primerange(3, 300) if p % 8 == 1]))
@settings(deadline=None, max_examples=40)
def test_random_nonresidue_variant(p: int) -> None:
    a = random.Random(p).randrange(p)
    root = tonelli_shanks_sqrt(p, a, strategy="random", rng=random.Random(p))
    if root is not None:
        assert root * root % p == a
    else:
        assert all(x * x % p != a for x in range(p))
