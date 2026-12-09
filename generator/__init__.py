"""Exact-order subgroup-generator construction and certification."""

from .context import SubgroupContext, make_subgroup_context, radical
from .search import (
    least_order_d_element,
    subgroup_generator_from_primitive_root,
    subgroup_generator_with_bound,
)
from .strategies import (
    GeneratorResult,
    check_subgroup_candidate,
    generator_from_primitive_root,
)

__all__ = [
    "GeneratorResult",
    "SubgroupContext",
    "check_subgroup_candidate",
    "generator_from_primitive_root",
    "least_order_d_element",
    "make_subgroup_context",
    "radical",
    "subgroup_generator_from_primitive_root",
    "subgroup_generator_with_bound",
]
