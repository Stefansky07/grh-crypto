"""Miller--Rabin correctness, base-strategy, and conditional-bound tests."""

import math

import pytest
from hypothesis import given, settings, strategies as st
from sympy import isprime

from common import Counter, is_prime_64
from primality import (
    FIRST_PRIMES_12,
    SINCLAIR_64_BASES,
    WitnessBoundError,
    bach_bound_integer,
    decompose_mr,
    is_prime_grh,
    least_strong_witness,
    miller_rabin_64,
    miller_rabin_with_bound,
    scan_all_witnesses,
    scan_prime_witnesses,
    strong_probable_prime,
    strong_witness,
)


def test_exhaustive_small_range() -> None:
    for n in range(10_000):
        assert miller_rabin_64(n) == bool(isprime(n))


@given(st.integers(min_value=0, max_value=(1 << 64) - 1))
@settings(deadline=None, max_examples=150)
def test_against_sympy(n: int) -> None:
    assert miller_rabin_64(n) == bool(isprime(n))


@pytest.mark.parametrize("n", [0, 1, 2, 3, 4, 9, 341, 561, 3215031751,
                              3825123056546413051, (1 << 61) - 1])
def test_known_primes_and_pseudoprimes(n: int) -> None:
    assert miller_rabin_64(n) == bool(isprime(n))
    if n >= 2:
        for base in SINCLAIR_64_BASES:
            assert strong_probable_prime(n, base) == (not strong_witness(n, base))


def test_default_bases_are_the_verified_prime_bound() -> None:
    assert miller_rabin_64(341, bases=SINCLAIR_64_BASES) is False
    assert miller_rabin_64(3825123056546413051, bases=FIRST_PRIMES_12[:-1]) is True
    assert miller_rabin_64(3825123056546413051) is False


def test_decomposition() -> None:
    for n in range(2, 500):
        d, s = decompose_mr(n)
        assert d % 2 == 1
        assert d * 2**s == n - 1


def test_witness_semantics_and_trial_division() -> None:
    counter = Counter()
    assert strong_witness(2047, 2, counter) is False
    assert counter.modular_exponentiations == 1
    assert strong_witness(2047, 3, counter) is True
    assert strong_probable_prime(9, 3) is False
    assert scan_prime_witnesses(9, 20).witness == 2
    assert scan_all_witnesses(9, 20).witness == 2


@pytest.mark.parametrize("n,witness", [(341, 2), (561, 2), (2047, 3),
                                       (1373653, 5), (25326001, 7),
                                       (3215031751, 11), (2152302898747, 13),
                                       (3474749660383, 17),
                                       (3825123056546413051, 37)])
def test_least_strong_witness(n: int, witness: int) -> None:
    assert least_strong_witness(n) == witness


def test_prime_only_reduces_candidates_and_measured_modpows() -> None:
    all_bases = Counter()
    primes = Counter()
    all_scan = scan_all_witnesses(3215031751, 37, all_bases)
    prime_scan = scan_prime_witnesses(3215031751, 37, primes)
    assert all_scan.witness == prime_scan.witness == 11
    assert all_scan.evaluated > prime_scan.evaluated
    assert all_bases.modular_exponentiations == primes.modular_exponentiations + 5


def test_grh_interface_is_conditional() -> None:
    ok, result = miller_rabin_with_bound(
        3215031751, 37, lambda n, bound: n == 3215031751 and bound == 37
    )
    assert not ok and result.witness == 11
    ok, result = miller_rabin_with_bound(
        3215031751, 37, lambda n, bound: n == 3215031751 and bound == 37,
        prime_only=True,
    )
    assert not ok and result.witness == 11
    ok, result = miller_rabin_with_bound(2, 37, lambda n, bound: True)
    assert ok and result.witness is None
    with pytest.raises(WitnessBoundError, match="certificate"):
        miller_rabin_with_bound(101, 37, lambda n, bound: False)
    with pytest.raises(WitnessBoundError, match="no witness"):
        is_prime_grh(101, 37)
    with pytest.raises(ValueError, match="odd"):
        least_strong_witness(4)


def test_all_integer_scan_consumes_integer_bound() -> None:
    counter = Counter()
    ok, result = miller_rabin_with_bound(
        3215031751, 11, lambda n, bound: n == 3215031751 and bound == 11, counter
    )
    assert not ok and result.witness == 11 and result.evaluated == 10
    assert counter.modular_exponentiations == 10


def test_prime_only_scan_counts_composite_candidates_skipped() -> None:
    all_scan = scan_all_witnesses(3215031751, 37)
    prime_scan = scan_prime_witnesses(3215031751, 37)
    assert all_scan.witness == prime_scan.witness == 11
    assert all_scan.evaluated == 10
    assert prime_scan.evaluated == 5
    assert prime_scan.skipped == 5


def test_certificate_contract_cannot_be_weakened_silently() -> None:
    with pytest.raises(WitnessBoundError, match="certificate"):
        miller_rabin_with_bound(
            3215031751, 11, lambda n, bound: n == 3215031751 and bound == 10,
            prime_only=True,
        )
    ok, result = miller_rabin_with_bound(
        3215031751, 11, lambda n, bound: n == 3215031751 and bound == 11,
        prime_only=True,
    )
    assert not ok and result.witness == 11 and result.evaluated == 5


def test_bach_integer_bound_is_conservative_transcript() -> None:
    for n in [2, 3, 10, 10**6, 10**100]:
        bound = bach_bound_integer(n)
        assert bound > 2 * math.log(n) ** 2
        assert bound >= 3


def test_prime_scan_never_treats_a_large_zero_residue_as_a_witness() -> None:
    for n, limit in [(9, 100), (15, 100), (101, 1000)]:
        result = scan_prime_witnesses(n, limit)
        if n < 100:
            assert result.witness is not None
        else:
            assert result.witness is None
            assert result.skipped == n - 2 - result.evaluated


def test_all_integer_scan_excludes_zero_residue_base_n() -> None:
    result = scan_all_witnesses(101, 1000)
    assert result.witness is None
    assert result.evaluated == 99


def test_trial_divisor_stops_before_charging_a_modpow() -> None:
    counter = Counter()
    result = scan_all_witnesses(6, 6, counter)
    assert result.witness == 2
    assert result.evaluated == 1
    assert counter.modular_exponentiations == 0


def test_shared_primality_counter_interface() -> None:
    counter = Counter()
    assert is_prime_64(101, counter) is True
    assert counter.primality_tests == 1
    assert counter.modular_exponentiations >= 1


def test_witness_at_large_bound_is_still_detected() -> None:
    result = scan_all_witnesses(9, 100)
    assert result.witness == 2
    assert result.evaluated == 1


def test_shared_and_module_primality_agree() -> None:
    for n in range(10_000):
        assert is_prime_64(n) == miller_rabin_64(n)


def test_zero_residue_matches_strong_test_convention() -> None:
    assert strong_probable_prime(2, 2) is True
    assert strong_probable_prime(9, 9) is True
    assert strong_witness(9, 9) is False
