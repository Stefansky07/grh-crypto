"""Countable exponentiation primitives for primitive-root experiments."""

from dataclasses import dataclass

from common import Counter


@dataclass(frozen=True)
class PowerCost:
    invocations: int = 0
    scalar_exponentiations: int = 0
    squarings: int = 0
    multiplications: int = 0


def pow_with_cost(base: int, exponent: int, modulus: int,
                  counter: Counter | None = None) -> tuple[int, PowerCost]:
    """Binary exponentiation with exact counts for this implementation."""
    if modulus <= 1:
        raise ValueError("modulus must be greater than one")
    if exponent < 0:
        raise ValueError("exponent must be nonnegative")
    if counter is not None:
        counter.modpow()
    if exponent == 0:
        return 1, PowerCost(1, 1, 0, 0)
    value = base % modulus
    squarings = multiplications = 0
    for bit in bin(exponent)[3:]:
        value = value * value % modulus
        squarings += 1
        if bit == "1":
            value = value * base % modulus
            multiplications += 1
    return value, PowerCost(1, 1, squarings, multiplications)


def batch_powers_with_cost(base: int, exponents: list[int], modulus: int,
                           counter: Counter | None = None) -> tuple[list[int], PowerCost]:
    """Compute powers using one shared table `base**(2**j)`.

    The table saves squarings but each output still needs its own set-bit
    multiplications. One invocation is recorded; `scalar_exponentiations`
    records how many scalar powers the batch represents.
    """
    if modulus <= 1:
        raise ValueError("modulus must be greater than one")
    if any(exponent < 0 for exponent in exponents):
        raise ValueError("exponents must be nonnegative")
    if not exponents:
        return [], PowerCost()
    if counter is not None:
        counter.modpow()
    width = max(exponents).bit_length()
    table = [base % modulus]
    for _ in range(1, width):
        table.append(table[-1] * table[-1] % modulus)
    values = []
    multiplications = 0
    for exponent in exponents:
        selected = [table[j] for j in range(exponent.bit_length()) if (exponent >> j) & 1]
        if not selected:
            values.append(1)
            continue
        value = selected[0]
        for factor in selected[1:]:
            value = value * factor % modulus
            multiplications += 1
        values.append(value)
    cost = PowerCost(1, len(exponents), max(0, width - 1), multiplications)
    return values, cost


def batch_powers(base: int, exponents: list[int], modulus: int,
                 counter: Counter | None = None) -> list[int]:
    """Return the values from `batch_powers_with_cost` without the cost object."""
    return batch_powers_with_cost(base, exponents, modulus, counter)[0]
