"""Primitive-root tests with explicit exponentiation-call accounting."""

from dataclasses import dataclass
from math import prod

from .context import PrimitiveRootContext, make_context
from .powers import PowerCost, batch_powers_with_cost, pow_with_cost


@dataclass(frozen=True)
class CheckResult:
    primitive: bool
    failed_factor: int | None
    cost: PowerCost
    strategy: str


def _cost(costs: list[PowerCost]) -> PowerCost:
    return PowerCost(sum(c.invocations for c in costs),
                     sum(c.scalar_exponentiations for c in costs),
                     sum(c.squarings for c in costs),
                     sum(c.multiplications for c in costs))


def check_candidate(context: PrimitiveRootContext, g: int, *,
                    strategy: str = "per_factor", counter=None) -> CheckResult:
    """Check a candidate in a validated context; candidates are not counted here.

    This low-level routine trusts `context`. Use `check_primitive_root` for
    validated inputs, or `make_context` once before a search loop.
    """
    if strategy not in ("per_factor", "shared_power", "batch"):
        raise ValueError("unknown primitive-root strategy")
    p = context.p
    if p == 2:
        return CheckResult(g % 2 == 1, None, PowerCost(), strategy)
    g %= p
    if g == 0:
        return CheckResult(False, None, PowerCost(), strategy)
    costs: list[PowerCost] = []
    if strategy == "per_factor":
        for factor, exponent in zip(context.prime_factors, context.exponents):
            value, cost = pow_with_cost(g, exponent, p, counter)
            costs.append(cost)
            if value == 1:
                return CheckResult(False, factor, _cost(costs), strategy)
    elif strategy == "shared_power":
        core, cost = pow_with_cost(g, (p - 1) // context.radical, p, counter)
        costs.append(cost)
        if core == 1:
            return CheckResult(False, context.prime_factors[0], _cost(costs), strategy)
        for factor in context.prime_factors:
            value, cost = pow_with_cost(core, context.radical // factor, p, counter)
            costs.append(cost)
            if value == 1:
                return CheckResult(False, factor, _cost(costs), strategy)
    else:
        values, cost = batch_powers_with_cost(g, list(context.exponents), p, counter)
        costs.append(cost)
        failed = next((f for f, value in zip(context.prime_factors, values)
                       if value == 1), None)
        if failed is not None:
            return CheckResult(False, failed, cost, strategy)
    return CheckResult(True, None, _cost(costs), strategy)


def check_primitive_root(p: int, g: int, prime_factors, *,
                         strategy: str = "per_factor", counter=None,
                         assume_prime: bool = False,
                         factor_primality_certificate=None) -> CheckResult:
    """Test a candidate given the complete distinct prime factors of p-1."""
    context = make_context(p, prime_factors, assume_prime=assume_prime,
                           factor_primality_certificate=factor_primality_certificate)
    return check_candidate(context, g, strategy=strategy, counter=counter)
