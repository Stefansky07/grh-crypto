"""Deterministic and randomized searches for least quadratic non-residues."""

from dataclasses import dataclass
import random

from common import Counter, is_prime_64, small_primes
from common.field import legendre_symbol


_MAX_64 = 1 << 64


def _validate_prime(p: int, assume_prime: bool) -> None:
    if p < 3:
        raise ValueError("p must be an odd prime")
    if not assume_prime:
        if p >= _MAX_64:
            raise ValueError("for p >= 2**64 supply assume_prime=True with a prime certificate")
        if not is_prime_64(p):
            raise ValueError("p must be prime")


@dataclass(frozen=True)
class SearchResult:
    value: int
    evaluations: int
    candidates: int


def certified_log_square_bound(p: int) -> int:
    """A rigorous integer bound `B > log(p)**2`, valid for every prime `p >= 3`.

    If `b = p.bit_length()`, then `log(p) < b`, hence `log(p)**2 < b**2`.
    Using an explicit integer bound avoids relying on floating-point rounding.
    """
    if p < 3:
        raise ValueError("p must be an odd prime")
    return p.bit_length() ** 2


def least_nonresidue_scan(p: int, limit: int | None = None,
                          counter: Counter | None = None, *,
                          assume_prime: bool = False) -> int:
    """Return the least non-residue; `limit` is an inclusive search bound."""
    _validate_prime(p, assume_prime)
    bound = certified_log_square_bound(p) if limit is None else limit
    for candidate in small_primes(bound):
        if counter is not None:
            counter.candidate()
        if legendre_symbol(candidate, p, counter) == -1:
            return candidate
    raise ValueError(f"no prime non-residue at most {bound}; supply a larger GRH bound")


def least_nonresidue_integer_scan(p: int, limit: int | None = None,
                                  counter: Counter | None = None, *,
                                  assume_prime: bool = False) -> int:
    """Return the least non-residue by testing every integer candidate."""
    _validate_prime(p, assume_prime)
    bound = certified_log_square_bound(p) if limit is None else limit
    for candidate in range(2, bound + 1):
        if counter is not None:
            counter.candidate()
        if legendre_symbol(candidate, p, counter) == -1:
            return candidate
    raise ValueError("search bound exhausted")


def least_nonresidue_random(p: int, rng: random.Random,
                            max_trials: int = 1024,
                            counter: Counter | None = None, *,
                            assume_prime: bool = False) -> int:
    """Return some non-residue, not necessarily the least one."""
    _validate_prime(p, assume_prime)
    if max_trials <= 0:
        raise ValueError("max_trials must be positive")
    for _ in range(max_trials):
        candidate = rng.randrange(2, p)
        if counter is not None:
            counter.candidate()
        if legendre_symbol(candidate, p, counter) == -1:
            return candidate
    raise RuntimeError("random search did not find a non-residue")


def search_result(function, *args, **kwargs) -> SearchResult:
    counter = Counter()
    value = function(*args, counter=counter, **kwargs)
    return SearchResult(value, counter.symbol_evaluations, counter.candidates)
