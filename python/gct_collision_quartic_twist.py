"""Test kernel directions whose fifth powers are a four-cycle of their vertices."""

import numpy as np
import sympy as sp
from sympy.polys.agca.extensions import MonogenicFiniteExtension
from sympy.polys.rings import ring

from gct_collision_direction import relabelings
from gct_collision_f25 import evaluate_batch
from gct_collision_fiber_net import polar_sextic_certificate
from gct_collision_quadrics import quotient_forms_at
from gct_collision_slice import kernel_from_edges
from gct_permanent_frobenius import TWISTS, extension_tables
from gct_permanent_plucker import pencil_coefficients


def quartic_candidates():
    """List S4 representatives of the pure four-cycle twist over F5."""
    permutation, modulus = TWISTS[-1]
    assert permutation == (1, 2, 3, 0) and modulus == (2, 0, 0, 0)
    digits, _, add, multiply, frob = extension_tables(modulus)
    elements = np.arange(len(digits))
    subfield = elements[frob[frob] == elements]
    assert len(elements) == 625 and len(subfield) == 25

    # With F(B)=gB the adjacent cycle is seeded by a in F625, and
    # the opposite edges by b in F25. Exactly F5* preserves this equality.
    a = np.repeat(elements, len(subfield))
    b = np.tile(subfield, len(elements))
    seed_digits = np.column_stack((digits[a], digits[b]))
    leading = seed_digits[np.arange(len(a)), np.argmax(seed_digits != 0, axis=1)]
    a, b = a[leading == 1], b[leading == 1]
    edges = np.array([a, b, frob[frob[frob[a]]], frob[a], frob[b], frob[frob[a]]])
    assert edges.shape == (6, 3906)
    assert np.array_equal(frob[edges], edges[[3, 4, 0, 5, 1, 2]])

    algebra, *variables = ring("a,b,c,d,e,f", sp.GF(5))
    pure = pencil_coefficients(algebra, (kernel_from_edges(variables),))
    for degree in (2, 3, 4):
        values = evaluate_batch(pure[degree, 0, 0], edges, add, multiply)
        edges = edges[:, values == 0]

    # Normalize projectively after relabeling, using F625* at this stage.
    inverse = np.argmax(multiply == 1, axis=1)

    def normalized(edges):
        scale = inverse[next(v for v in edges if v)]
        return tuple(int(multiply[v, scale]) for v in edges)

    representatives = {min(normalized(e) for e in relabelings(point) if e[0])
                       for point in edges.T}
    assert edges.shape[1] == 20 and len(representatives) == 5
    print(f"Four-cycle twist: {edges.shape[1]} pure projective points, "
          f"{len(representatives)} vertex orbits.")
    return sorted(representatives), digits


def verify_quartic_twist():
    representatives, digits = quartic_candidates()
    w = sp.Symbol("w")
    field = MonogenicFiniteExtension(sp.Poly(w**4+2, w, modulus=5))
    for point in representatives:
        edges = [field(sum(int(c)*w**i for i, c in enumerate(digits[v]))) for v in point]
        assert edges[0] == field.one
        forms = quotient_forms_at(edges, field)
        polar_sextic_certificate(forms, field)
    print("Verified a polar sextic inverse on each of the five four-cycle orbits.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("the certificate requires Python assertions")
    verify_quartic_twist()
