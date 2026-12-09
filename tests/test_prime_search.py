"""NTT-friendly progression search, counters, and certificate boundaries."""

import pytest
from sympy import factorint, isprime, primerange

from common import Counter
from prime_search import search_ntt_prime


def test_small_inputs_exhaustively_match_sympy():
    for n in range(2, 25):
        for bits in range(3, 10):
            low = (1 << (bits - 1)) // n
            high = ((1 << bits) - 1) // n
            if (low * n + 1).bit_length() != bits:
                low += 1
            if (high * n + 1).bit_length() != bits:
                high -= 1
            candidates = [c for c in range(low, high + 1) if (c * n + 1).bit_length() == bits]
            expected = next((c for c in candidates if isprime(c * n + 1)), None)
            for strategy in ("sequential", "sieve"):
                if expected is None:
                    with pytest.raises(RuntimeError):
                        search_ntt_prime(n, bits, strategy=strategy)
                else:
                    result = search_ntt_prime(n, bits, strategy=strategy)
                    assert result.c == expected
                    assert isprime(result.p)
                    assert (result.p - 1) % n == 0
                    assert result.candidates >= 1


def test_random_search_returns_valid_prime_and_accounting():
    counter = Counter()
    result = search_ntt_prime(64, 32, strategy="random", max_candidates=100,
                              seed=2026, counter=counter)
    assert result.p % 64 == 1
    assert result.p.bit_length() == 32
    assert isprime(result.p)
    assert result.candidates == counter.candidates
    assert result.primality_tests == counter.primality_tests


def test_budget_exhaustion_and_invalid_parameters():
    with pytest.raises(RuntimeError, match="budget exhausted"):
        search_ntt_prime(64, 3, max_candidates=1)
    for n in (0, 1, -2, True, 2.5):
        with pytest.raises(ValueError, match="n must"):
            search_ntt_prime(n, 16)
    for bits in (0, 2, True, 8.5):
        with pytest.raises(ValueError, match="bits must"):
            search_ntt_prime(8, bits)
    with pytest.raises(ValueError, match="strategy"):
        search_ntt_prime(8, 16, strategy="unknown")
    with pytest.raises(ValueError, match="max_candidates"):
        search_ntt_prime(8, 16, max_candidates=0)


def test_large_prime_certificate_is_explicit():
    n = 1 << 32
    bits = 65
    with pytest.raises(ValueError, match="certificate"):
        search_ntt_prime(n, bits)
    calls = []
    result = search_ntt_prime(n, bits, prime_certificate=lambda p: calls.append(p) or isprime(p))
    assert calls and all(p >= 1 << 64 for p in calls)
    assert isprime(result.p)
