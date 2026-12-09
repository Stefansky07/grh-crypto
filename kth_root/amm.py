"""Prime-power AMM extraction using only a q-nonresidue."""

from math import isqrt

from common import Counter


def modpow(a: int, exponent: int, p: int, counter: Counter) -> int:
    counter.modpow()
    return pow(a, exponent, p)


def multiply(a: int, b: int, p: int, counter: Counter) -> int:
    counter.field_multiplications += 1
    return a * b % p


def _primary_log(y, base, q, height, p, counter):
    """Return the canonical log in a subgroup of order q**height."""
    if y == 1:
        return 0
    # Every digit probe uses the same order-q base. Build its baby steps once.
    probe_power = q ** (height - 1)
    unity = modpow(base, probe_power, p, counter)
    width = isqrt(q - 1) + 1
    babies = {}
    value = 1
    for j in range(width):
        babies[value] = j
        value = multiply(value, unity, p, counter)
    stride = modpow(value, -1, p, counter)

    exponent, place = 0, 1
    while y != 1:
        probe = modpow(y, probe_power, p, counter)
        for offset in range(0, q, width):
            if probe in babies:
                digit = offset + babies[probe]
                break
            probe = multiply(probe, stride, p, counter)
        else:
            raise AssertionError("order-q digit is missing")

        exponent += digit * place
        if digit:
            y = multiply(y, modpow(base, -digit, p, counter), p, counter)
        if probe_power == 1:
            if y != 1:
                raise AssertionError("nontrivial residual after the last digit")
            break
        base = modpow(base, q, p, counter)
        place *= q
        probe_power //= q
    return exponent


def prime_power_root(a, q, e, valuation, c, p, counter):
    """Given a q**e power and a q-nonresidue c, extract exactly e roots."""
    f = (p - 1) // q ** valuation
    g = modpow(c, f, p, counter)
    base = modpow(g, q ** e, p, counter)
    projection = modpow(a, f, p, counter)
    t = _primary_log(projection, base, q, valuation - e, p, counter)

    # q*x = 1 + f*w. Before each step r^f = g^(q*T).
    w = pow(-f, -1, q)
    x = (1 + f * w) // q
    T = q ** (e - 1) * t
    r = a
    for _ in range(e):
        r = multiply(modpow(r, x, p, counter), modpow(g, -w * T, p, counter),
                     p, counter)
        counter.corrections += 1
        T //= q
    return r
