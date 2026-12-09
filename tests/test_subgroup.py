"""Exact-order subgroup correctness, certificates, and accounting."""

import pytest
from sympy import factorint, n_order, primerange

from common import Counter
from generator import (
    check_subgroup_candidate,
    generator_from_primitive_root,
    least_order_d_element,
    make_subgroup_context,
    subgroup_generator_from_primitive_root,
    subgroup_generator_with_bound,
)

STRATEGIES = ("per_factor", "shared_power")


def expected_order(value, p, d):
    return value % p != 0 and pow(value, d, p) == 1 and all(
        pow(value, d // factor, p) != 1 for factor in factorint(d))


def test_exhaustive_small_fields_and_orders():
    for p_value in primerange(2, 160):
        p = int(p_value)
        for d in range(1, p):
            if (p - 1) % d:
                continue
            factors = tuple(factorint(d))
            context = make_subgroup_context(p, d, factors)
            for value in range(p):
                for strategy in STRATEGIES:
                    check = check_subgroup_candidate(context, value, strategy=strategy)
                    assert check.primitive == expected_order(value, p, d)
            for strategy in STRATEGIES:
                result = least_order_d_element(context, strategy=strategy)
                assert result.value == next(
                    x for x in range(1, p) if n_order(x, p) == d)


@pytest.mark.parametrize("p,d", [(41, 8), (41, 40), (97, 12), (65537, 16)])
def test_primitive_power_has_exact_order(p, d):
    context = make_subgroup_context(
        p, d, tuple(factorint(d)), complete_prime_factors=tuple(factorint(p - 1)))
    for strategy in STRATEGIES:
        result = subgroup_generator_from_primitive_root(context, strategy=strategy)
        assert pow(result.value, d, p) == 1
        assert n_order(result.value, p) == d


def test_prime_factor_tests_alone_are_not_sufficient():
    context = make_subgroup_context(41, 8, (2,))
    assert pow(6, 4, 41) != 1
    assert check_subgroup_candidate(context, 6).failed_factor is None


def test_order_one_and_negative_candidates():
    context = make_subgroup_context(41, 1, ())
    assert check_subgroup_candidate(context, 42).primitive
    assert not check_subgroup_candidate(context, 2).primitive
    assert least_order_d_element(context).value == 1
    assert not check_subgroup_candidate(context, -1).primitive


def test_primitive_root_precondition_is_checked():
    context = make_subgroup_context(41, 8, (2,), complete_prime_factors=(2, 5))
    with pytest.raises(ValueError, match="not a primitive root"):
        generator_from_primitive_root(context, 1)
    with pytest.raises(ValueError, match="complete factors"):
        generator_from_primitive_root(make_subgroup_context(41, 8, (2,)), 6)


def test_invalid_limits_strategies_and_external_bound():
    context = make_subgroup_context(41, 8, (2,))
    for limit in (0, -1, True, 1.5):
        with pytest.raises(ValueError, match="limit"):
            least_order_d_element(context, limit=limit)
    with pytest.raises(ValueError, match="strategy"):
        least_order_d_element(context, strategy="batch")
    with pytest.raises(ValueError, match="strategy"):
        check_subgroup_candidate(make_subgroup_context(41, 1, ()), 1,
                                 strategy="batch")
    with pytest.raises(RuntimeError, match="bound exhausted"):
        least_order_d_element(context, limit=1)
    with pytest.raises(RuntimeError, match="bound exhausted"):
        least_order_d_element(context, limit=2)
    with pytest.raises(ValueError, match="certificate rejected"):
        subgroup_generator_with_bound(context, 40, lambda p, d, bound: False)
    assert subgroup_generator_with_bound(
        context, 40, lambda p, d, bound: (p, d, bound) == (41, 8, 40)).value == 3


def test_validation_and_cost_counters():
    with pytest.raises(ValueError, match="divide"):
        make_subgroup_context(41, 7, (7,))
    with pytest.raises(ValueError, match="incomplete"):
        make_subgroup_context(41, 8, ())
    with pytest.raises(ValueError, match="certified prime"):
        make_subgroup_context(41, 8, (4,))
    context = make_subgroup_context(41, 8, (2,), complete_prime_factors=(2, 5))
    counter = Counter()
    result = subgroup_generator_from_primitive_root(context, counter=counter)
    assert counter.candidates == 6
    assert counter.modular_exponentiations == 11
    assert result.check.cost.invocations == 3
    assert result.check.cost.scalar_exponentiations == 3
