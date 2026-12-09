"""Randomized primitive-root sampling, distinct from least-root search."""

from collections.abc import Callable, Iterable
import random

from common import Counter

from .context import make_context
from .strategies import CheckResult, check_candidate


def sample_primitive_root(
    p: int,
    prime_factors: Iterable[int],
    rng: random.Random,
    *,
    max_draws: int = 1024,
    counter: Counter | None = None,
    assume_prime: bool = False,
    factor_primality_certificate: Callable[[int], bool] | None = None,
) -> tuple[int, CheckResult]:
    """Return some primitive root, not necessarily the least one.

    Nonzero residues are sampled without replacement. At most `max_draws`
    random draws and distinct candidates are examined, using O(max_draws)
    memory. RuntimeError reports budget exhaustion, not nonexistence.
    Only `per_factor` checks are used; caller counters aggregate all work.
    """
    if max_draws < 1:
        raise ValueError("max_draws must be positive")
    context = make_context(
        p, prime_factors, assume_prime=assume_prime,
        factor_primality_certificate=factor_primality_certificate)
    counter = counter or Counter()
    if p == 2:
        counter.candidate()
        return 1, check_candidate(context, 1, counter=counter)
    seen: set[int] = set()
    for _ in range(max_draws):
        candidate = rng.randrange(1, p)
        if candidate in seen:
            continue
        seen.add(candidate)
        counter.candidate()
        result = check_candidate(context, candidate, counter=counter)
        if result.primitive:
            return candidate, result
    raise RuntimeError("random primitive-root sample draw budget exhausted")
