"""Primitive-root construction, sampling, and exponentiation accounting."""

from .context import MAX_64, PrimitiveRootContext, make_context, validate_prime
from .powers import (
    PowerCost,
    batch_powers,
    batch_powers_with_cost,
    pow_with_cost,
)
from .sampling import sample_primitive_root
from .search import SearchResult, least_primitive_root, primitive_root_with_bound
from .strategies import CheckResult, check_candidate, check_primitive_root

__all__ = [
    "MAX_64",
    "CheckResult",
    "PowerCost",
    "PrimitiveRootContext",
    "SearchResult",
    "batch_powers",
    "batch_powers_with_cost",
    "check_candidate",
    "check_primitive_root",
    "least_primitive_root",
    "make_context",
    "pow_with_cost",
    "primitive_root_with_bound",
    "sample_primitive_root",
    "validate_prime",
]
