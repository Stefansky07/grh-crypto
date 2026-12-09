"""Least prime-power nonresidues and certified generator construction."""

from dataclasses import dataclass
import random

from common import Counter, is_prime_64

_MAX_64 = 1 << 64


def validate_prime(p: int, assume_prime: bool = False) -> None:
    if p < 3:
        raise ValueError("p must be an odd prime")
    if not assume_prime:
        if p >= _MAX_64:
            raise ValueError("p >= 2**64 requires assume_prime=True and a certificate")
        if not is_prime_64(p):
            raise ValueError("p must be prime")


def validate_factorization(n: int, factors, *, certificate=None) -> dict[int, int]:
    result = {}
    for q, e in factors.items() if hasattr(factors, "items") else factors:
        if (not isinstance(q, int) or isinstance(q, bool) or q < 2 or
                not isinstance(e, int) or isinstance(e, bool) or e < 1 or
                q < _MAX_64 and is_prime_64(q) is False):
            raise ValueError("invalid prime factorization")
        if q in result:
            raise ValueError("duplicate factors")
        if q >= _MAX_64:
            if certificate is None or certificate(q) is not True:
                raise ValueError("large factors require an explicit certificate")
        result[q] = e
    product = 1
    for q, e in result.items():
        product *= q ** e
    if product != n:
        raise ValueError("factorization does not multiply back to p-1")
    return result


@dataclass(frozen=True)
class NonresidueResult:
    value: int
    candidates: int
    evaluations: int


def _is_nonresidue(candidate: int, q: int, p: int,
                   counter: Counter | None) -> bool:
    value = pow(candidate % p, (p - 1) // q, p)
    if counter is not None:
        counter.modpow()
        counter.symbol()
    return value != 1


def least_q_nonresidue(p: int, q: int, *, limit: int | None = None,
                       counter: Counter | None = None,
                       assume_prime: bool = False,
                       factor_primality_certificate=None) -> NonresidueResult:
    """Scan integers, not just primes; an inclusive exhausted bound is an error."""
    validate_prime(p, assume_prime)
    if (not isinstance(q, int) or isinstance(q, bool) or q < 2 or
            (p - 1) % q or q < _MAX_64 and is_prime_64(q) is False or
            q >= _MAX_64 and (factor_primality_certificate is None or
                             factor_primality_certificate(q) is not True)):
        raise ValueError("q must be certified prime and divide p-1")
    bound = p if limit is None else limit
    if not isinstance(bound, int) or isinstance(bound, bool) or bound < 1:
        raise ValueError("limit must be a positive integer")
    evaluations = 0
    for candidate in range(1, min(bound, p - 1) + 1):
        if counter is not None:
            counter.candidate()
        evaluations += 1
        if _is_nonresidue(candidate, q, p, counter):
            return NonresidueResult(candidate, evaluations, evaluations)
    raise RuntimeError("nonresidue search bound exhausted; not a nonexistence proof")


def random_q_nonresidue(p: int, q: int, rng: random.Random, *,
                        max_trials: int = 1024, counter: Counter | None = None,
                        assume_prime: bool = False,
                       factor_primality_certificate=None) -> NonresidueResult:
    validate_prime(p, assume_prime)
    if (not isinstance(q, int) or isinstance(q, bool) or q < 2 or
            (p - 1) % q or q < _MAX_64 and is_prime_64(q) is False or
            q >= _MAX_64 and (factor_primality_certificate is None or
                             factor_primality_certificate(q) is not True)):
        raise ValueError("q must be certified prime and divide p-1")
    if max_trials < 1:
        raise ValueError("max_trials must be positive")
    for trial in range(1, max_trials + 1):
        candidate = rng.randrange(1, p)
        if counter is not None:
            counter.candidate()
        if _is_nonresidue(candidate, q, p, counter):
            return NonresidueResult(candidate, trial, trial)
    raise RuntimeError("random nonresidue budget exhausted; not a nonexistence proof")
