"""Deterministic modular square roots over odd prime fields."""

import random

from common import Counter, is_prime_64, mod_pow, small_primes
from common.field import legendre_symbol
from nonresidue import certified_log_square_bound

_MAX_64 = 1 << 64


def _validate_prime(p: int, assume_prime: bool) -> None:
    if p < 3 or p % 2 == 0:
        raise ValueError("p must be an odd prime")
    if not assume_prime:
        if p >= _MAX_64:
            raise ValueError("for p >= 2**64 supply assume_prime=True with a prime certificate")
        if not is_prime_64(p):
            raise ValueError("p must be prime")


def _validate_input(p: int, a: int, assume_prime: bool) -> int:
    _validate_prime(p, assume_prime)
    if not 0 <= a <= p:
        raise ValueError("a must satisfy 0 <= a <= p")
    return a % p


def _canonical(p: int, root: int) -> int:
    root %= p
    return min(root, p - root)


def _two_adic(p: int) -> tuple[int, int]:
    s = 0
    q = p - 1
    while q % 2 == 0:
        s += 1
        q //= 2
    return s, q


def _find_nonresidue(p: int, strategy: str, rng: random.Random | None,
                     counter: Counter, max_trials: int = 1024) -> int:
    bound = certified_log_square_bound(p)
    if strategy == "prime_only":
        candidates: iter[int] = iter(small_primes(bound))
    elif strategy == "integer":
        candidates = iter(range(2, bound + 1))
    elif strategy == "random":
        if max_trials <= 0:
            raise ValueError("max_trials must be positive")
        if rng is None:
            rng = random.Random()
        candidates = (rng.randrange(2, p) for _ in range(max_trials))
    else:
        raise ValueError("unknown non-residue search strategy")
    for candidate in candidates:
        counter.candidate()
        if legendre_symbol(candidate, p, counter) == -1:
            return candidate
    raise ValueError("non-residue search bound exhausted")


def _tonelli_shanks_core(p: int, a: int, z: int, counter: Counter) -> int:
    """Solve a nonzero square modulo p, given a certified non-residue z."""
    s, q = _two_adic(p)
    c = mod_pow(z, q, p, counter)
    r = mod_pow(a, (q + 1) // 2, p, counter)
    t = mod_pow(a, q, p, counter)
    m = s
    while t != 1:
        i, ti = 0, t
        while ti != 1:
            ti = ti * ti % p
            i += 1
        b = mod_pow(c, 1 << (m - i - 1), p, counter)
        r = r * b % p
        b2 = b * b % p
        t = t * b2 % p
        c = b2
        m = i
    return _canonical(p, r)


def tonelli_shanks_sqrt(p: int, a: int, *, nonresidue: int | None = None,
                        strategy: str = "prime_only", rng: random.Random | None = None,
                        max_trials: int = 1024, counter: Counter | None = None,
                        assume_prime: bool = False) -> int | None:
    """Return the canonical square root, or None if no root exists.

    A supplied non-residue is certified before use; an invalid certificate
    raises ValueError rather than entering the update loop.
    """
    a = _validate_input(p, a, assume_prime)
    if nonresidue is not None and not 2 <= nonresidue < p:
        raise ValueError("non-residue must satisfy 2 <= z < p")
    if a == 0:
        return 0
    counter = counter or Counter()
    if legendre_symbol(a, p, counter) != 1:
        return None
    z = nonresidue
    if z is None:
        z = _find_nonresidue(p, strategy, rng, counter, max_trials)
    else:
        counter.candidate()
        if legendre_symbol(z, p, counter) != -1:
            raise ValueError("non-residue certificate is invalid")
    return _tonelli_shanks_core(p, a, z, counter)


def _find_cipolla_parameter(p: int, a: int, counter: Counter) -> int:
    """Find t with t^2-a a non-residue; existence is unconditional."""
    for t in range(p):
        counter.candidate()
        if legendre_symbol((t * t - a) % p, p, counter) == -1:
            return t
    raise ArithmeticError("no Cipolla parameter exists")


def _cipolla_core(p: int, a: int, t: int, counter: Counter,
                  return_b: bool = False) -> int | tuple[int, int]:
    b = (t * t - a) % p
    x, y = 1, 0
    u, v = t, 1
    n = (p + 1) // 2
    counter.modpow()
    while n:
        if n & 1:
            x, y = (x * u + y * v * b) % p, (x * v + y * u) % p
        u, v = (u * u + v * v * b) % p, 2 * u * v % p
        n >>= 1
    if y:
        raise ArithmeticError("Cipolla returned a nonzero quadratic coefficient")
    return (x, y) if return_b else _canonical(p, x)


def cipolla_sqrt(p: int, a: int, *, return_b: bool = False,
                 parameter: int | None = None, counter: Counter | None = None,
                 assume_prime: bool = False) -> int | tuple[int, int] | None:
    """Cipolla's algorithm in F_p[x]/(x^2-(t^2-a)).

    `return_b=True` retains the historical name but returns `(x, y)`, the
    coefficients of 1 and omega, not the parameter `b = t^2-a`.
    """
    a = _validate_input(p, a, assume_prime)
    if parameter is not None and not 0 <= parameter < p:
        raise ValueError("Cipolla parameter must satisfy 0 <= t < p")
    if a == 0:
        return (0, 0) if return_b else 0
    counter = counter or Counter()
    if legendre_symbol(a, p, counter) != 1:
        return None
    t = parameter
    if t is None:
        t = _find_cipolla_parameter(p, a, counter)
    else:
        counter.candidate()
        if legendre_symbol((t * t - a) % p, p, counter) != -1:
            raise ValueError("Cipolla parameter certificate is invalid")
    return _cipolla_core(p, a, t, counter, return_b)


def modular_sqrt_atkin(p: int, a: int, *, counter: Counter | None = None,
                       assume_prime: bool = False) -> int | None:
    """Use the one-exponent formulas for p = 3 mod 4 or p = 5 mod 8."""
    a = _validate_input(p, a, assume_prime)
    if a == 0:
        return 0
    counter = counter or Counter()
    if p % 4 == 3:
        if legendre_symbol(a, p, counter) != 1:
            return None
        return _canonical(p, mod_pow(a, (p + 1) // 4, p, counter))
    if p % 8 == 5:
        root = mod_pow(a, (p + 3) // 8, p, counter)
        if root * root % p != a:
            root = root * mod_pow(2, (p - 1) // 4, p, counter) % p
        return _canonical(p, root) if root * root % p == a else None
    raise ValueError("Atkin shortcut requires p = 3 mod 4 or p = 5 mod 8")


def modular_sqrt(p: int, a: int, *, strategy: str = "prime_only",
                 cipolla: bool = False, rng: random.Random | None = None,
                 max_trials: int = 1024, counter: Counter | None = None,
                 assume_prime: bool = False) -> int | None:
    """Count non-residue search separately from the root-finding work."""
    a = _validate_input(p, a, assume_prime)
    counter = counter or Counter()
    if a == 0:
        return 0
    if p % 4 == 3 or p % 8 == 5:
        return modular_sqrt_atkin(p, a, counter=counter, assume_prime=True)
    if cipolla:
        return cipolla_sqrt(p, a, counter=counter, assume_prime=True)
    return tonelli_shanks_sqrt(p, a, strategy=strategy, rng=rng,
                               max_trials=max_trials, counter=counter,
                               assume_prime=True)


def solve_sqrt(p: int, a: int, *, algorithm: str = "auto",
               strategy: str = "prime_only", rng: random.Random | None = None,
               max_trials: int = 1024, counter: Counter | None = None,
               assume_prime: bool = False) -> int | None:
    """Dispatch among general and shortcut algorithms, sharing all counters."""
    if algorithm == "auto":
        return modular_sqrt(p, a, strategy=strategy, rng=rng,
                            max_trials=max_trials, counter=counter,
                            assume_prime=assume_prime)
    if algorithm == "tonelli_shanks":
        return tonelli_shanks_sqrt(p, a, strategy=strategy, rng=rng,
                                   max_trials=max_trials, counter=counter,
                                   assume_prime=assume_prime)
    if algorithm == "cipolla":
        return cipolla_sqrt(p, a, counter=counter, assume_prime=assume_prime)
    if algorithm == "atkin":
        return modular_sqrt_atkin(p, a, counter=counter, assume_prime=assume_prime)
    raise ValueError("unknown square-root algorithm")