"""Exact-order tests and deterministic subgroup-generator strategies."""

from dataclasses import dataclass

from common import Counter
from primitive_root import PowerCost, check_primitive_root, pow_with_cost
from primitive_root.strategies import CheckResult

from .context import SubgroupContext, radical


@dataclass(frozen=True)
class GeneratorResult:
    value: int
    strategy: str
    order: int
    check: CheckResult


def _total(costs) -> PowerCost:
    return PowerCost(
        sum(cost.invocations for cost in costs),
        sum(cost.scalar_exponentiations for cost in costs),
        sum(cost.squarings for cost in costs),
        sum(cost.multiplications for cost in costs),
    )


def check_subgroup_candidate(
    context: SubgroupContext,
    candidate: int,
    *,
    strategy: str = "per_factor",
    counter: Counter | None = None,
) -> CheckResult:
    """Check exact order d using x^d=1 and all prime-divisor tests.

    The prime-divisor tests alone are insufficient: without x^d=1 they need
    not imply that d divides the order. Candidate counting belongs to callers.
    """
    counter = counter or Counter()
    if strategy not in {"per_factor", "shared_power"}:
        raise ValueError("unknown subgroup strategy")
    candidate %= context.p
    if candidate == 0:
        return CheckResult(False, None, PowerCost(), strategy)
    if context.order == 1:
        return CheckResult(candidate == 1, None, PowerCost(), strategy)
    costs = []
    value, cost = pow_with_cost(candidate, context.order, context.p, counter)
    costs.append(cost)
    if value != 1:
        return CheckResult(False, None, _total(costs), strategy)
    if strategy == "per_factor":
        for factor, exponent in zip(context.prime_factors, context.exponents):
            value, cost = pow_with_cost(candidate, exponent, context.p, counter)
            costs.append(cost)
            if value == 1:
                return CheckResult(False, factor, _total(costs), strategy)
    else:
        r = radical(context.prime_factors)
        core, cost = pow_with_cost(candidate, context.order // r,
                                   context.p, counter)
        costs.append(cost)
        value, cost = pow_with_cost(core, r, context.p, counter)
        costs.append(cost)
        if value != 1:
            return CheckResult(False, None, _total(costs), strategy)
        for factor in context.prime_factors:
            value, cost = pow_with_cost(core, r // factor, context.p, counter)
            costs.append(cost)
            if value == 1:
                return CheckResult(False, factor, _total(costs), strategy)
    return CheckResult(True, None, _total(costs), strategy)


def generator_from_primitive_root(
    context: SubgroupContext,
    root: int,
    *,
    strategy: str = "per_factor",
    counter: Counter | None = None,
) -> GeneratorResult:
    """Raise an explicitly certified primitive root to (p-1)/d.

    Certification uses the complete factorization of p-1 and one extra
    exponentiation. This validates the precondition rather than trusting it.
    """
    if context.complete_prime_factors is None:
        raise ValueError("primitive-root construction requires complete factors of p-1")
    certification = check_primitive_root(
        context.p, root, context.complete_prime_factors, strategy=strategy,
        counter=counter, assume_prime=context.assume_prime,
        factor_primality_certificate=context.factor_primality_certificate)
    if not certification.primitive:
        raise ValueError("root is not a primitive root")
    value, cost = pow_with_cost(root, context.primitive_exponent,
                                context.p, counter)
    check = CheckResult(True, None, _total((certification.cost, cost)),
                        "primitive_power")
    return GeneratorResult(value, check.strategy, context.order, check)
