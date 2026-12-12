"""Power-of-two NTT, inverse transform, and linear/negacyclic convolution."""

from dataclasses import dataclass

from primitive_root.context import make_context
from primitive_root.search import least_primitive_root
from primitive_root.strategies import check_primitive_root


@dataclass(frozen=True)
class NTTContext:
    p: int
    n: int
    root: int
    max_coefficient_bits: int = 64


def make_ntt_context(p: int, n: int, prime_factors, *, assume_prime: bool = False,
                     factor_primality_certificate=None) -> NTTContext:
    """Certify p and n|p-1, then construct an exact-order-n root by powering."""
    context = make_context(p, prime_factors, assume_prime=assume_prime,
                           factor_primality_certificate=factor_primality_certificate)
    if not isinstance(n, int) or isinstance(n, bool) or n < 1:
        raise ValueError("n must be a positive integer")
    if (p - 1) % n:
        raise ValueError("n must divide p-1")
    root = least_primitive_root(context.p, context.prime_factors,
                                assume_prime=assume_prime,
                                factor_primality_certificate=factor_primality_certificate).value
    if not check_primitive_root(p, root, context.prime_factors,
                                assume_prime=assume_prime).primitive:
        raise AssertionError("primitive-root certificate failed")
    return NTTContext(p, n, pow(root, (p - 1) // n, p))


def _inputs(context: NTTContext, values, *, size=None, centered=False):
    expected = len(values) if size is None else size
    if size is None and context.n % len(values):
        raise ValueError("vector length must divide the context order")
    if len(values) != expected:
        raise ValueError("vector length does not match the requested size")
    limit = (context.p - 1) // 2 if centered else context.p
    invalid = any(not isinstance(x, int) or isinstance(x, bool)
                  or not -limit <= x <= limit for x in values) if centered else any(
        not isinstance(x, int) or isinstance(x, bool) or not 0 <= x < limit
        for x in values)
    if invalid:
        raise ValueError("coefficient outside the certified representative range")
    if centered and context.p % 2 == 0:
        raise ValueError("centered coefficients require an odd modulus")
    return [x % context.p for x in values]


def _ntt_dit(context: NTTContext, data):
    """Recursive decimation-in-time transform with negative-exponent roots."""
    length = len(data)
    if length == 1:
        return data
    half = length // 2
    even = _ntt_dit(context, data[::2])
    odd = _ntt_dit(context, data[1::2])
    step = context.n // length
    return ([((even[j] + odd[j] * pow(context.root, -(j * step), context.p))
              % context.p) for j in range(half)] +
            [((even[j] - odd[j] * pow(context.root, -(j * step), context.p))
              % context.p) for j in range(half)])


def ntt(context: NTTContext, values):
    """Forward NTT: sum_j a_j root^(-ij), without normalization."""
    data = _inputs(context, values)
    length = len(data)
    if length & (length - 1):
        raise ValueError("NTT size must be a power of two")
    if context.n % length:
        raise ValueError("context order must be divisible by transform size")
    return _ntt_dit(context, data)


def intt(context: NTTContext, values):
    """Inverse NTT: n^-1 sum_j A_j root^(ij)."""
    data = _inputs(context, values)
    length = len(data)
    if length & (length - 1):
        raise ValueError("NTT size must be a power of two")
    if context.n % length:
        raise ValueError("context order must be divisible by transform size")
    if pow(length, -1, context.p) == 0:
        raise ValueError("transform size must be invertible modulo p")
    root = pow(context.root, -1, context.p)
    inverse_context = NTTContext(context.p, context.n, root)
    values = _ntt_dit(inverse_context, data)
    return [value * pow(length, -1, context.p) % context.p for value in values]


def convolution(context: NTTContext, left, right):
    """Return n padded cyclic coefficients; callers specify a linear bound separately."""
    if len(left) + len(right) - 1 > context.n:
        raise ValueError("linear convolution exceeds the certified bound")
    a = _inputs(context, list(left) + [0] * (context.n - len(left)), size=context.n)
    b = _inputs(context, list(right) + [0] * (context.n - len(right)), size=context.n)
    return intt(context, [x * y % context.p for x, y in zip(ntt(context, a),
                                                           ntt(context, b))])


def negacyclic_convolution(context: NTTContext, left, right):
    """Reduce modulo x^(n/2)+1; context must have primitive n-th root."""
    n = context.n
    if n % 2 or pow(context.root, n, context.p) != 1 or pow(context.root, n // 2, context.p) == 1:
        raise ValueError("negacyclic convolution requires a primitive 2m-th root for m=n/2")
    if len(left) > n // 2 or len(right) > n // 2:
        raise ValueError("negacyclic inputs may have at most n/2 coefficients")
    a = _inputs(context, list(left) + [0] * (n - len(left)), size=n)
    b = _inputs(context, list(right) + [0] * (n - len(right)), size=n)
    result = intt(context, [x * y % context.p for x, y in zip(ntt(context, a),
                                                           ntt(context, b))])
    return [(result[i] - result[i + n // 2]) % context.p for i in range(n // 2)]
