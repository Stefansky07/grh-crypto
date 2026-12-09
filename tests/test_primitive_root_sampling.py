"""Randomized primitive-root baseline correctness and accounting tests."""

import random

import pytest
from sympy import factorint, primerange

from common import Counter
from primitive_root import check_primitive_root, sample_primitive_root


class SequenceRandom:
    def __init__(self, values):
        self.values = iter(values)

    def randrange(self, start, stop):
        assert start == 1 and stop == 41
        return next(self.values)


def test_sampling_is_seeded_and_checks_a_real_root() -> None:
    for p in (2, 3, 41, 101, 65537):
        factors = tuple(factorint(p - 1))
        first = sample_primitive_root(p, factors, random.Random(2026))
        second = sample_primitive_root(p, factors, random.Random(2026))
        assert first[0] == second[0]
        assert first[1].primitive
        assert check_primitive_root(p, first[0], factors).primitive


def test_without_replacement_draw_budget_and_counters() -> None:
    rng = SequenceRandom([25, 25, 27, 6])
    counter = Counter()
    root, check = sample_primitive_root(
        41, (2, 5), rng, max_draws=4, counter=counter)
    assert root == 6
    assert check.primitive
    assert counter.candidates == 3
    assert counter.modular_exponentiations == 5


def test_budget_exhaustion_is_not_nonexistence() -> None:
    counter = Counter()
    with pytest.raises(RuntimeError, match="budget exhausted"):
        sample_primitive_root(
            41, (2, 5), SequenceRandom([25, 25]), max_draws=2,
            counter=counter)
    assert counter.candidates == 1
    with pytest.raises(ValueError, match="max_draws"):
        sample_primitive_root(41, (2, 5), random.Random(1), max_draws=0)


def test_prime_two_has_one_draw_and_no_power() -> None:
    counter = Counter(candidates=7)
    root, check = sample_primitive_root(
        2, (), random.Random(1), counter=counter)
    assert root == 1 and check.primitive
    assert counter.candidates == 8
    assert counter.modular_exponentiations == 0


def test_small_prime_samples_are_primitive_and_reproducible() -> None:
    for p_value in primerange(2, 300):
        p = int(p_value)
        factors = tuple(factorint(p - 1))
        root, check = sample_primitive_root(
            p, factors, random.Random(p), max_draws=256)
        assert check.primitive
        assert 1 <= root < p
        assert check_primitive_root(p, root, factors).primitive
        repeated, _ = sample_primitive_root(
            p, factors, random.Random(p), max_draws=256)
        assert repeated == root
