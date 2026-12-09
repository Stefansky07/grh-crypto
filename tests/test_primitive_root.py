"""Primitive-root correctness and certificate tests."""

import pytest
from sympy import factorint, primerange, primitive_root

from common import Counter
from primitive_root import (
    PowerCost,
    check_primitive_root,
    least_primitive_root,
    make_context,
    primitive_root_with_bound,
)

STRATEGIES = ("per_factor", "shared_power", "batch")


def test_known_least_roots() -> None:
    expected = {2: 1, 3: 2, 5: 2, 7: 3, 11: 2, 13: 2, 17: 3, 19: 2,
                23: 5, 41: 6, 71: 7, 65537: 3, 998244353: 3}
    for p, root in expected.items():
        factors = tuple(factorint(p - 1))
        for strategy in STRATEGIES:
            result = least_primitive_root(p, factors, strategy=strategy)
            assert result.value == root
            assert result.candidates == root
            assert result.last_check.primitive


def test_exhaustive_small_prime_fields() -> None:
    for p_value in primerange(2, 300):
        p = int(p_value)
        factors = tuple(factorint(p - 1))
        expected = int(primitive_root(p))
        for g in range(p):
            expected_primitive = g > 0 and pow(g, p - 1, p) == 1 and all(
                pow(g, (p - 1) // factor, p) != 1 for factor in factors)
            for strategy in STRATEGIES:
                result = check_primitive_root(p, g, factors, strategy=strategy)
                assert result.primitive == expected_primitive
        assert least_primitive_root(p, factors).value == expected


def test_normalization_and_zero_candidate() -> None:
    for strategy in STRATEGIES:
        assert check_primitive_root(41, 6 + 41, (2, 5), strategy=strategy).primitive
        zero = check_primitive_root(41, 0, (2, 5), strategy=strategy)
        assert not zero.primitive
        assert zero.cost == PowerCost()
        assert zero.failed_factor is None


@pytest.mark.parametrize("factors", [(2, 2), (4,), (2,), (2, 3), (2, 5, 7), (5,)])
def test_invalid_factorizations_are_rejected(factors: tuple[int, ...]) -> None:
    with pytest.raises(ValueError):
        make_context(41, factors)


@pytest.mark.parametrize("p", [-3, 0, 1, 4, 9, 41 * 43])
def test_nonprime_moduli_are_rejected(p: int) -> None:
    with pytest.raises(ValueError):
        make_context(p, (2,))


def test_prime_two() -> None:
    counter = Counter()
    result = least_primitive_root(2, (), counter=counter)
    assert result.value == 1
    assert result.candidates == 1
    assert result.counter.candidates == 1
    assert result.counter.modular_exponentiations == 0
    populated = Counter(candidates=9, modular_exponentiations=4)
    again = least_primitive_root(2, (), counter=populated)
    assert again.candidates == 1
    assert populated.candidates == 10
    assert populated.modular_exponentiations == 4
    assert check_primitive_root(2, 3, ()).primitive
    assert not check_primitive_root(2, 2, ()).primitive
    with pytest.raises(ValueError):
        make_context(2, (2,))


def test_explicit_large_prime_certificate() -> None:
    p = 18446744073709551629
    factors = (2, 7, 658812288346769701)
    with pytest.raises(ValueError, match="assume_prime"):
        least_primitive_root(p, factors)
    result = least_primitive_root(p, factors, assume_prime=True, limit=4)
    assert result.value == 2
    assert result.candidates == 2


def test_large_factor_primality_certificate() -> None:
    p = 811656739243220271677
    q = 18446744073709551629
    factors = (2, 11, q)
    with pytest.raises(ValueError, match="certified prime"):
        make_context(p, factors, assume_prime=True)
    with pytest.raises(ValueError, match="certified prime"):
        make_context(p, factors, assume_prime=True,
                     factor_primality_certificate=lambda n: False)
    with pytest.raises(ValueError, match="invalid prime factor"):
        make_context(p, (2, 11, q**2), assume_prime=True,
                     factor_primality_certificate=lambda n: True)
    context = make_context(p, factors, assume_prime=True,
                           factor_primality_certificate=lambda n: n == q)
    assert context.prime_factors == factors


"""Exact modular-power costs and batch equivalence."""

import pytest
from sympy import factorint

from common import Counter
from primitive_root import (
    batch_powers_with_cost,
    check_primitive_root,
    pow_with_cost,
)


@pytest.mark.parametrize("exponent", [0, 1, 2, 3, 15, 16, 31, 255])
def test_scalar_power_cost(exponent: int) -> None:
    counter = Counter()
    value, cost = pow_with_cost(3, exponent, 101, counter)
    assert value == pow(3, exponent, 101)
    assert counter.modular_exponentiations == 1
    assert cost.invocations == 1
    assert cost.scalar_exponentiations == 1
    assert cost.squarings == max(0, exponent.bit_length() - 1)
    assert cost.multiplications == max(0, exponent.bit_count() - 1)


def test_batch_values_and_exact_cost() -> None:
    exponents = [0, 1, 3, 7, 16, 31]
    counter = Counter()
    values, cost = batch_powers_with_cost(3, exponents, 101, counter)
    assert values == [pow(3, exponent, 101) for exponent in exponents]
    assert counter.modular_exponentiations == 1
    assert cost.invocations == 1
    assert cost.scalar_exponentiations == len(exponents)
    assert cost.squarings == max(exponents).bit_length() - 1
    assert cost.multiplications == sum(max(0, exponent.bit_count() - 1)
                                      for exponent in exponents)


def test_empty_batch_has_no_invocation() -> None:
    counter = Counter()
    assert batch_powers_with_cost(3, [], 101, counter) == ([], batch_powers_with_cost(
        3, [], 101)[1])
    assert counter.modular_exponentiations == 0


def test_strategy_invocation_accounting() -> None:
    factors = tuple(factorint(40))
    counter = Counter()
    per_factor = check_primitive_root(41, 6, factors, counter=counter)
    assert per_factor.cost.invocations == 2
    assert counter.modular_exponentiations == 2
    shared = check_primitive_root(41, 6, factors, strategy="shared_power")
    assert shared.cost.invocations == 3
    assert shared.cost.scalar_exponentiations == 3
    batch = check_primitive_root(41, 6, factors, strategy="batch")
    assert batch.cost.invocations == 1
    assert batch.cost.scalar_exponentiations == 2
    assert batch.cost.squarings < per_factor.cost.squarings


def test_early_exit_and_batch_full_pass() -> None:
    factors = tuple(factorint(40))
    per_factor = check_primitive_root(41, 3, factors)
    assert per_factor.failed_factor == 5
    assert per_factor.cost.invocations == 2
    batch = check_primitive_root(41, 3, factors, strategy="batch")
    assert batch.failed_factor == 5
    assert batch.cost.invocations == 1
    assert batch.cost.scalar_exponentiations == 2


def test_search_separates_candidate_and_power_counts() -> None:
    counter = Counter()
    result = least_primitive_root(41, (2, 5), counter=counter)
    assert result.counter is counter
    assert counter.candidates == 6
    assert counter.modular_exponentiations == 8
    assert result.candidates == 6


def test_bound_certificate_is_required() -> None:
    with pytest.raises(ValueError, match="certificate"):
        primitive_root_with_bound(41, (2, 5), 6, lambda p, b: False)
    result = primitive_root_with_bound(41, (2, 5), 6, lambda p, b: p == 41 and b == 6)
    assert result.value == 6
