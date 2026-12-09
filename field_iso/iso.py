"""Explicit finite-field isomorphisms by finding a root of the target polynomial."""

from dataclasses import dataclass

from common import Counter
from common.poly import degree, divmod_poly, monic, mul, validate_modulus
from irreducible import rabin_irreducible

Poly = dict[int, int]


def evaluate(f: Poly, root: Poly, modulus: Poly, p: int) -> Poly:
    """Evaluate f(root) in F_p[x]/(modulus) using Horner's rule."""
    out: Poly = {}
    for i in range(degree(f), -1, -1):
        out = divmod_poly(mul(out, root, p), modulus, p)[1]
        c = f.get(i, 0) % p
        if c:
            out[0] = (out.get(0, 0) + c) % p
            if not out[0]:
                del out[0]
    return out


def _evaluate_scalar(f: Poly, root: int, p: int) -> int:
    value = 0
    for i, c in f.items():
        value = (value + c * pow(root, i, p)) % p
    return value


def _roots(f: Poly, modulus: Poly, p: int, counter: Counter | None) -> list[Poly]:
    """Enumerate all roots in the equal-degree quotient, including zero."""
    roots = []
    for code in range(p ** degree(modulus)):
        if counter is not None:
            counter.candidate()
        candidate = {i: (code // p ** i) % p for i in range(degree(modulus))
                     if (code // p ** i) % p}
        if evaluate(f, candidate, modulus, p) == {}:
            roots.append(candidate)
    return roots


def find_root(f: Poly, modulus: Poly, p: int, counter: Counter | None = None) -> Poly:
    """Find a root of irreducible f in F_p[x]/(modulus), exhaustively."""
    validate_modulus(p)
    if degree(f) != degree(modulus):
        raise ValueError("equal-degree representations are required")
    if degree(f) < 1 or not rabin_irreducible(f, p) or not rabin_irreducible(modulus, p):
        raise ValueError("both defining polynomials must be irreducible")
    if degree(f) == 1:
        root = -f.get(0, 0) * pow(f[1], -1, p) % p
        if _evaluate_scalar(f, root, p) == 0:
            return {0: root} if root else {}
        raise RuntimeError("linear root computation failed")
    roots = _roots(f, modulus, p, counter)
    if not roots:
        raise RuntimeError("an irreducible polynomial must have a root in the equal-degree field")
    return roots[0]


@dataclass(frozen=True)
class FieldIsomorphism:
    """Maps F_p[x]/(f) to F_p[y]/(g) by sending x to a root of g."""

    p: int
    source: Poly
    target: Poly
    source_root: Poly
    target_root: Poly

    def apply(self, value: Poly) -> Poly:
        return evaluate(value, self.source_root, self.target, self.p)

    def inverse(self, value: Poly) -> Poly:
        return evaluate(value, self.target_root, self.source, self.p)


def isomorphism(f: Poly, g: Poly, p: int, counter: Counter | None = None) -> FieldIsomorphism:
    """Construct both directions of the root-induced isomorphism."""
    validate_modulus(p)
    if degree(f) != degree(g) or degree(f) < 1:
        raise ValueError("equal positive degrees are required")
    if not rabin_irreducible(f, p) or not rabin_irreducible(g, p):
        raise ValueError("both defining polynomials must be irreducible")
    f, g = monic(f, p), monic(g, p)
    forward_root = find_root(f, g, p, counter)
    if degree(f) == 1:
        # Both quotients are the prime field; these maps fix scalar elements.
        inverse_root = find_root(g, f, p, counter)
        return FieldIsomorphism(p, f, g, forward_root, inverse_root)
    inverse_roots = _roots(g, f, p, counter)
    inverse_root = next(
        (root for root in inverse_roots
         if evaluate(forward_root, root, f, p) == {1: 1}),
        None,
    )
    if inverse_root is None:
        raise RuntimeError("could not pair the inverse root")
    return FieldIsomorphism(p, f, g, forward_root, inverse_root)
