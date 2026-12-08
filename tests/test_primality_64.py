"""Exact Miller--Rabin tests for the unsigned 64-bit range."""

import random

from hypothesis import given, settings, strategies as st
from sympy import isprime

from common import is_prime_trial, is_prime_64


def test_trial_division_agreement() -> None:
    for n in range(50_000):
        assert is_prime_64(n) == is_prime_trial(n)


@given(st.integers(min_value=0, max_value=(1 << 64) - 1))
@settings(deadline=None, max_examples=100)
def test_against_sympy(n: int) -> None:
    assert is_prime_64(n) == bool(isprime(n))


def test_edge_and_strong_pseudoprime_cases() -> None:
    assert is_prime_64(0) is False
    assert is_prime_64(1) is False
    assert is_prime_64((1 << 61) - 1) is True
    assert is_prime_64(341550071728321) is False
    assert is_prime_64(3825123056546413051) is False
    for n in (-1, 1 << 64):
        try:
            is_prime_64(n)
        except ValueError:
            pass
        else:
            raise AssertionError("out-of-range input was not rejected")
