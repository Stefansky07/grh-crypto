"""Direct and primitive-root-based exact-order subgroup searches."""

from common import Counter
from primitive_root import least_primitive_root

from .context import SubgroupContext
from .strategies import (
    GeneratorResult,
    check_subgroup_candidate,
    generator_from_primitive_root,
)


def least_order_d_element(
    context: SubgroupContext,
    *,
    strategy: str = "per_factor",
    limit: int | None = None,
    counter: Counter | None = None,
) -> GeneratorResult:
    """Find the least positive residue of exact order d by a bounded scan.

    Exhaustion raises RuntimeError; it is not a proof of nonexistence. GRH
    may supply an external search bound, but is never assumed implicitly.
    """
    counter = counter or Counter()
    if strategy not in {"per_factor", "shared_power"}:
        raise ValueError("unknown subgroup strategy")
    if limit is not None and (not isinstance(limit, int) or isinstance(limit, bool)
                              or limit < 1):
        raise ValueError("limit must be positive")
    stop = context.p if limit is None else min(context.p, limit + 1)
    for candidate in range(1, stop):
        counter.candidate()
        check = check_subgroup_candidate(
            context, candidate, strategy=strategy, counter=counter)
        if check.primitive:
            return GeneratorResult(candidate, strategy, context.order, check)
    raise RuntimeError("subgroup-generator search bound exhausted")


def subgroup_generator_from_primitive_root(
    context: SubgroupContext,
    *,
    strategy: str = "per_factor",
    counter: Counter | None = None,
) -> GeneratorResult:
    """Find a primitive root, validate it, and raise it to (p-1)/d."""
    if context.complete_prime_factors is None:
        raise ValueError("primitive-root construction requires complete factors of p-1")
    counter = counter or Counter()
    primitive = least_primitive_root(
        context.p, context.complete_prime_factors, strategy=strategy,
        counter=counter, assume_prime=context.assume_prime,
        factor_primality_certificate=context.factor_primality_certificate)
    result = generator_from_primitive_root(
        context, primitive.value, strategy=strategy, counter=counter)
    return GeneratorResult(result.value, result.strategy, context.order, result.check)


def subgroup_generator_with_bound(
    context: SubgroupContext,
    bound: int,
    certificate,
    *,
    strategy: str = "per_factor",
    counter: Counter | None = None,
) -> GeneratorResult:
    """Scan to an inclusive bound accepted by an explicit external certificate.

    The callback certifies existence/search cost for (p, d, bound); this API
    neither establishes nor hides the mathematical content of that certificate.
    """
    if not certificate(context.p, context.order, bound):
        raise ValueError("subgroup-generator bound certificate rejected")
    return least_order_d_element(context, strategy=strategy, limit=bound,
                                 counter=counter)
