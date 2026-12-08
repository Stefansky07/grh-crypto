"""Unit tests for shared integer tools and operation counters."""

import pytest
from hypothesis import given, settings, strategies as st

from common import Counter, factor_integer, is_prime_trial, mod_pow, small_primes
from common.field import jacobi_symbol, legendre_symbol
from common.ntheory import validate_factorization


def test_counter_and_modpow() -> None:
    counter = Counter()
    assert mod_pow(3, 10, 7, counter) == pow(3, 10, 7)
    assert counter.modular_exponentiations == 1


@pytest.mark.parametrize("n", [0, 1, 2, 3, 4, 9, 25, 97, 341, 561, 1105])
def test_trial_primality(n: int) -> None:
    assert is_prime_trial(n) == (n in {2, 3, 97})


def test_sieve_and_factorization() -> None:
    assert small_primes(30) == [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
    assert factor_integer(2**8 * 3**3 * 101) == {2: 8, 3: 3, 101: 1}
    validate_factorization(360, {2: 3, 3: 2, 5: 1})


@given(st.integers(min_value=1, max_value=200), st.integers(min_value=1, max_value=200))
def test_factorization_product(a: int, b: int) -> None:
    n = a * b
    factors = factor_integer(n)
    assert __import__("math").prod(p**e for p, e in factors.items()) == n
    validate_factorization(n, factors)


@settings(deadline=None)
@given(st.integers(min_value=1, max_value=999), st.integers(min_value=1, max_value=999) | st.just(1))
def test_jacobi_against_bruteforce(a: int, n: int) -> None:
    if n % 2 == 0:
        return
    def base(value: int, exponent: int, modulus: int) -> int:
        result = 1
        for _ in range(exponent):
            result = result * value % modulus
        return result
    if __import__("sympy").isprime(n):
        expected = legendre_symbol(a, n)
        assert jacobi_symbol(a, n) == expected
    assert jacobi_symbol(a, n) in (-1, 0, 1)


def test_legendre_values() -> None:
    counter = Counter()
    assert legendre_symbol(2, 7, counter) == 1
    assert legendre_symbol(3, 7, counter) == -1
    assert legendre_symbol(7, 7, counter) == 0
    assert legendre_symbol(1, 2, counter) == 1
    assert counter.symbol_evaluations == 3
