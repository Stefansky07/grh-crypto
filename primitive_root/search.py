"""Least primitive-root searches with separate candidate and power counts."""

from collections.abc import Callable, Iterable
from dataclasses import asdict, dataclass

from common import Counter

from .context import make_context
from .strategies import CheckResult, check_candidate


@dataclass(frozen=True)
class SearchResult:
    value: int
    candidates: int
    last_check: CheckResult
    counter: Counter

    def as_dict(self) -> dict:
        return {
            "value": self.value,
            "candidates": self.candidates,
            "last_check": {
                "primitive": self.last_check.primitive,
                "failed_factor": self.last_check.failed_factor,
                "cost": asdict(self.last_check.cost),
                "strategy": self.last_check.strategy,
            },
            "counter": self.counter.as_dict(),
        }


def least_primitive_root(
    p: int,
    prime_factors: Iterable[int],
    *,
    strategy: str = "per_factor",
    limit: int | None = None,
    counter: Counter | None = None,
    assume_prime: bool = False,
    factor_primality_certificate: Callable[[int], bool] | None = None,
) -> SearchResult:
    """Return the least primitive root, scanning positive representatives.

    `limit` is an inclusive candidate bound, not a theorem that a root exists
    below it. Exhaustion raises RuntimeError. p=2 returns 1 with no modular
    exponentiation. Candidate and power counters are maintained separately.
    """
    if limit is not None and limit < 1:
        raise ValueError("limit must be positive")
    context = make_context(p, prime_factors, assume_prime=assume_prime,
                           factor_primality_certificate=factor_primality_certificate)
    counter = counter or Counter()
    if p == 2:
        counter.candidate()
        result = check_candidate(context, 1, strategy=strategy)
        return SearchResult(1, 1, result, counter)
    if limit is None:
        candidates: Iterable[int] = range(1, p)
    else:
        candidates = range(1, min(limit, p - 1) + 1)
    for candidate in candidates:
        counter.candidate()
        result = check_candidate(context, candidate, strategy=strategy, counter=counter)
        if result.primitive:
            return SearchResult(candidate, candidate, result, counter)
    raise RuntimeError("primitive-root search bound exhausted")


def primitive_root_with_bound(
    p: int,
    prime_factors: Iterable[int],
    bound: int,
    certificate: Callable[[int], bool],
    *,
    strategy: str = "per_factor",
    counter: Counter | None = None,
    assume_prime: bool = False,
    factor_primality_certificate: Callable[[int], bool] | None = None,
) -> SearchResult:
    """Scan to `bound` only after an explicit caller-supplied root-bound certificate.

    This interface does not establish any GRH bound: `certificate` must return
    True for the actual `(p, bound)` pair to constitute a certified search.
    """
    if bound < 1:
        raise ValueError("bound must be positive")
    if not certificate(p, bound):
        raise ValueError("primitive-root bound certificate rejected")
    return least_primitive_root(
        p, prime_factors, strategy=strategy, limit=bound, counter=counter,
        assume_prime=assume_prime,
        factor_primality_certificate=factor_primality_certificate,
    )
