"""Test quadratic common lines at directions fixed by a prime-order vertex permutation.

Use edge order 01, 02, 03, 12, 13, 23 and normalize the first vertex sum to
one. The fixed-face exclusion covers every direction with a zero vertex sum.
"""

import sympy as sp
from sympy.polys.rings import ring

from gct_collision_direction import relabelings
from gct_collision_fiber_net import polar_sextic_certificate
from gct_collision_quadrics import quotient_forms_at
from gct_collision_slice import kernel_from_edges
from gct_collision_translated_sections import shape_points
from gct_permanent_plucker import PERMUTATIONS, pencil_coefficients


def fixed_edges(kind, b, c, d):
    """Parametrize each eigenspace after imposing m0=1."""
    a = 1 - b - c
    if kind == "transposition":  # (01)
        return a, b, c, b, c, d
    if kind == "double_plus":  # (01)(23), eigenvalue 1
        return a, b, c, c, b, d
    if kind == "double_minus":  # (01)(23), eigenvalue -1
        return 0*b, b, 1-b, b-1, -b, 0*b
    if kind == "three_cycle":  # (012), eigenvalue 1
        return b, b, 1-2*b, b, 1-2*b, 1-2*b
    raise ValueError(f"unknown stabilizer type: {kind}")


def pure_coefficients(algebra, edges):
    return [f.as_expr() for f in
            pencil_coefficients(algebra, (kernel_from_edges(edges),)).values()]


def stabilized_directions():
    """Yield (kind, residue field, edges) once per eligible closed point of each model."""
    # An eigenvector with all vertex sums nonzero has eigenvalue 1 at a
    # permutation fixing any vertex. This handles (01) and (012).
    line, b = ring("b", sp.GF(5))
    for kind in ("double_minus", "three_cycle"):
        coefficients = pure_coefficients(line, fixed_edges(kind, b, line.zero, line.zero))
        assert list(sp.groebner(coefficients, *line.symbols, modulus=5)) == [1]

    algebra, b, c, z = ring("b,c,zeta", sp.GF(5))
    for kind, shear, degrees in (
        ("transposition", 2, [2, 2, 2, 4, 6, 8]),
        ("double_plus", 1, [4, 4, 8, 8]),
    ):
        # z=d+shear*c separates all points. The linear shape equations
        # recover b,c over each residue field; squarefreeness gives 24 points.
        edges = fixed_edges(kind, b, c, z-shear*c)
        coefficients = pure_coefficients(algebra, edges)
        basis = sp.groebner(coefficients, *algebra.symbols, modulus=5, order="grevlex").fglm("lex")
        parameter = algebra.symbols[-1]
        eliminant = sp.Poly(basis[-1], parameter, modulus=5)
        assert eliminant.degree() == 24 and eliminant.gcd(eliminant.diff()).degree() == 0
        points = shape_points(basis)
        assert points is not None and sorted(field.rank for field, _ in points) == degrees
        for field, values in points:
            bv, cv, zv = (values[v] for v in algebra.symbols)
            point = fixed_edges(kind, bv, cv, zv-shear*cv)
            e01, e02, e03, e12, e13, e23 = point
            assert e01+e02+e03 == field.one
            if all((e01+e12+e13, e02+e12+e23, e03+e13+e23)):
                yield kind, field, point


def verify_stabilizers():
    labels = {"transposition": (1, 0, 2, 3), "double_plus": (1, 0, 3, 2)}
    support = dict.fromkeys(labels, 0)
    for kind, field, edges in stabilized_directions():
        orbit = list(relabelings(edges))
        # sum(image[:3]) recovers the unique projective scale because m0(B)=1.
        fixed = []
        for permutation, image in zip(PERMUTATIONS, orbit):
            scale = sum(image[:3])
            if all(a == scale*b for a, b in zip(image, edges)):
                fixed.append(permutation)
        assert fixed == [(0, 1, 2, 3), labels[kind]]
        image = next(image for image in orbit if image[0])
        forms = quotient_forms_at([a/image[0] for a in image], field)
        polar_sextic_certificate(forms, field)
        support[kind] += field.rank
        print(f"{kind}, residue degree {field.rank}: verified polar sextic inverse.")
    assert support == {"transposition": 24, "double_plus": 24}
    # Exact order-two stabilizers make the conjugate fixed loci disjoint.
    total = 6*support["transposition"] + 3*support["double_plus"]
    print(f"Excluded {total} geometric directions in {total//12} vertex-permutation orbits.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("the certificate requires Python assertions")
    verify_stabilizers()
