"""NTT correctness against direct DFT, naive convolution, and SymPy."""

import random

import pytest
from sympy import factorint, isprime, n_order

from ntt import convolution, intt, make_ntt_context, negacyclic_convolution, ntt


def naive_dft(values, root, p):
    return [sum(value * pow(root, -i * j, p) for j, value in enumerate(values)) % p
            for i in range(len(values))]


def naive_convolution(left, right):
    result = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i + j] += a * b
    return result


@pytest.mark.parametrize("p,n", [(17, 2), (17, 4), (17, 8), (17, 16),
                                  (97, 8), (97, 16), (193, 16), (257, 32)])
def test_dft_roundtrip_and_naive_convolution(p, n):
    context = make_ntt_context(p, n, factorint(p - 1))
    assert pow(context.root, n, p) == 1
    assert n_order(context.root, p) == n
    values = [(i * i + 3 * i + 1) % p for i in range(n)]
    assert ntt(context, values) == naive_dft(values, context.root, p)
    assert intt(context, ntt(context, values)) == values
    left, right = values[:n // 2], values[n // 2:]
    expected = naive_convolution(left, right) + [0] * (n - len(left) - len(right) + 1)
    assert convolution(context, left, right) == [x % p for x in expected]


def test_smaller_transform_size():
    context = make_ntt_context(97, 16, factorint(96))
    values = [3, 1, 4, 1]
    root = pow(context.root, context.n // len(values), context.p)
    assert ntt(context, values) == naive_dft(values, root, context.p)
    assert intt(context, ntt(context, values)) == values


def test_negacyclic_requires_primitive_double_root_and_matches_reduction():
    context = make_ntt_context(193, 32, factorint(192))
    m = context.n // 2
    left = [1, 2, 3, 4]
    right = [5, 6, 7, 8]
    full = naive_convolution(left, right)
    expected = [(full[i] if i < len(full) else 0) -
                (full[i + m] if i + m < len(full) else 0)
                for i in range(m)]
    assert negacyclic_convolution(context, left, right) == [x % 193 for x in expected]
    invalid = make_ntt_context(31, 3, factorint(30))
    with pytest.raises(ValueError, match="primitive 2m-th root"):
        negacyclic_convolution(invalid, [1], [2])


def naive_negacyclic(left, right, m, p):
    """Schoolbook product modulo x^m+1, folding each term by x^m = -1."""
    result = [0] * m
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[(i + j) % m] += a * b if i + j < m else -a * b
    return [value % p for value in result]


def test_negacyclic_folds_x_squared_to_minus_one():
    context = make_ntt_context(5, 4, factorint(4))
    assert negacyclic_convolution(context, [0, 1], [0, 1]) == [4, 0]


@pytest.mark.parametrize("p,n", [(17, 2), (17, 8), (97, 16), (193, 32), (257, 64)])
def test_negacyclic_full_length_inputs_match_naive_reduction(p, n):
    context = make_ntt_context(p, n, factorint(p - 1))
    m = n // 2
    rng = random.Random(2026)
    cases = [([p - 1] * m, [p - 1] * m)]
    cases += [([rng.randrange(p) for _ in range(m)], [rng.randrange(p) for _ in range(m)])
              for _ in range(20)]
    for left, right in cases:
        assert negacyclic_convolution(context, left, right) == naive_negacyclic(left, right, m, p)


def test_invalid_context_and_coefficients():
    with pytest.raises(ValueError, match="divide"):
        make_ntt_context(97, 7, factorint(96))
    with pytest.raises(ValueError, match="incomplete"):
        make_ntt_context(97, 8, (2,))
    context = make_ntt_context(97, 8, factorint(96))
    for values in ([0] * 7, [0] * 3, [-1] + [0] * 7, [97] + [0] * 7,
                   [True] + [0] * 7):
        with pytest.raises(ValueError):
            ntt(context, values)
    with pytest.raises(ValueError, match="exceeds"):
        convolution(context, [1] * 8, [1] * 8)
