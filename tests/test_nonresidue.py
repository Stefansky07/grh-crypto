"""Correctness and minimality tests for non-residue search."""

import math
import random

import pytest
from hypothesis import given, settings, strategies as st
from sympy import primerange

from common import Counter
from common.field import legendre_symbol
from nonresidue import certified_log_square_bound, least_nonresidue_integer_scan, least_nonresidue_random, least_nonresidue_scan


@pytest.mark.parametrize("p", list(primerange(3, 500)))
def test_minimality_exhaustive(p: int) -> None:
    counter = Counter()
    result = least_nonresidue_scan(p, counter=counter)
    expected = next(n for n in range(2, p) if legendre_symbol(n, p) == -1)
    assert result == expected == least_nonresidue_integer_scan(p)
    assert counter.symbol_evaluations == len(list(primerange(2, result + 1)))


@given(st.sampled_from(sorted(primerange(3, 1000))))
@settings(deadline=None, max_examples=50)
def test_random_search(p: int) -> None:
    result = least_nonresidue_random(p, random.Random(2026))
    assert 2 <= result < p
    assert legendre_symbol(result, p) == -1


def test_explicit_bounds_and_edges() -> None:
    assert least_nonresidue_scan(3) == 2
    with pytest.raises(ValueError):
        least_nonresidue_scan(2)
    with pytest.raises(ValueError):
        least_nonresidue_scan(9)
    with pytest.raises(ValueError):
        least_nonresidue_scan(7, limit=2)
    assert least_nonresidue_scan(7, limit=3) == 3
    assert math.ceil(math.log(7) ** 2) == 4
    assert certified_log_square_bound(7) == 9
    assert certified_log_square_bound(7) > math.log(7) ** 2
    large_prime = (1 << 61) - 1
    assert least_nonresidue_scan(large_prime, assume_prime=True) == 3
    with pytest.raises(ValueError):
        least_nonresidue_scan(1 << 64)
    with pytest.raises(ValueError):
        least_nonresidue_random(7, random.Random(1), max_trials=0)


def test_prime_only_reduces_symbol_evaluations() -> None:
    p = 1009
    primes = Counter()
    integers = Counter()
    a = least_nonresidue_scan(p, counter=primes)
    b = least_nonresidue_integer_scan(p, counter=integers)
    assert a == b
    assert primes.symbol_evaluations < integers.symbol_evaluations
