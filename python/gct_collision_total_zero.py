"""Reconstruct the three common-line sections on the total-edge-sum-zero curve at five.

Input is the seven-column output of gct_common_line_resultants --total-zero,
in the degree-seven field and packing used by the fixed-face verifier.
"""

import argparse
from itertools import product
from pathlib import Path

import numpy as np
import sympy as sp
from flint import nmod_mat, nmod_poly
from sympy.polys.rings import ring

from gct_collision_slice import kernel_from_edges
from gct_common_line_image_algebra import SampleField, WEIGHTS, determinant, export_bezout
from gct_permanent_plucker import pencil_coefficients


# X=x² and Y=y². The initial terms Y² and X³ leave these six monomials.
BASIS = tuple(product(range(3), range(2)))


def pure_relations():
    """Pass the three homogeneous permanent equations to the Klein four quotient."""
    algebra, r, s, x, y, z = ring("r,sigma,x,y,zeta", sp.GF(5))
    t = -r-s
    edges = (r+x, s+y, t+z, t-z, s-y, r-x)
    pure = pencil_coefficients(algebra, (kernel_from_edges(edges),))
    R, S, X, Y, Z, W = sp.symbols("R S X Y Z W")

    def descend(polynomial):
        terms = []
        for (i, j, a, b, c), value in polynomial.items():
            assert a % 2 == b % 2 == c % 2
            terms.append(int(value)*R**i*S**j*X**(a//2)*Y**(b//2)*Z**(c//2)*W**(a % 2))
        return sum(terms)

    def reduce(expression):
        return sp.Poly(expression, R, S, X, Y, Z, W, modulus=5).as_expr()

    q2, q3, q4 = [descend(pure[i, 0, 0]) for i in (2, 3, 4)]
    z_squared = reduce(Z-3*q2)
    xyz = reduce(W-q3.subs(Z, z_squared))
    assert {Z, W}.isdisjoint(z_squared.free_symbols | xyz.free_symbols)
    conic = reduce(q4.subs(Z, z_squared))
    cubic = reduce(xyz**2-X*Y*z_squared)
    return (R, S, X, Y), (conic, cubic), tuple(pure[i, 0, 0] for i in (2, 3, 4))


def multiplication_table(symbols, equations):
    """Verify the free basis over F5[R,S] and form its multiplication table at R=1."""
    r, s, x, y = symbols

    def order(exponents):
        i, j, *parameters = exponents
        return (i+j, i, j, *parameters)

    homogeneous = sp.groebner(equations, y, x, r, s, modulus=5, order=order)
    assert {p.LM(order=order).exponents for p in homogeneous.polys} == {(2, 0, 0, 0), (0, 3, 0, 0)}
    for p in homogeneous.polys:
        assert len({2*(i+j)+k+l for i, j, k, l in p.monoms()}) == 1
    affine = sp.groebner([p.subs(r, 1) for p in equations], y, x, s, modulus=5, order=order)
    table = {}
    for i, (a, b) in enumerate(BASIS):
        for j, (c, d) in enumerate(BASIS[:i+1]):
            product_weight = 2*(a+b+c+d)
            product_monomial = x**(a+c)*y**(b+d)
            remainder = affine.reduce(product_monomial)[1]
            coefficients = [[] for _ in BASIS]
            for (v, u, power), value in sp.Poly(remainder, y, x, s, modulus=5).terms():
                assert power+2*(u+v) <= product_weight
                block = coefficients[BASIS.index((u, v))]
                block.extend([0]*max(0, power+1-len(block)))
                block[power] = int(value) % 5
            table[i, j] = table[j, i] = [nmod_poly(block, 5) for block in coefficients]
    return table


def field_equation(polynomial, coordinates, field):
    total = np.zeros_like(coordinates[-1])
    for powers, coefficient in polynomial.items():
        term = int(coefficient) % 5
        for value, exponent in zip(coordinates, powers):
            term = field.mul(term, field.power(value, exponent))
        total = field.add(total, term)
    return total


def recover_sections(evaluations, pure):
    """Full column rank identifies every weighted section even on a reducible curve."""
    field = SampleField()
    rows = np.loadtxt(evaluations, dtype=np.int64, ndmin=2)
    assert rows.shape == (464, 7) and np.all((rows >= 0) & (rows < field.size))
    s, x, y, z, g2, g3, g4 = rows.astype(np.int32).T
    coordinates = (np.ones_like(s), s, x, y, z)
    assert all(np.all(field_equation(q, coordinates, field) == 0) for q in pure)

    X, Y = field.mul(x, x), field.mul(y, y)
    orbit_data = (s, X, Y, field.mul(field.mul(x, y), z))
    geometric_points = set()
    for _ in range(7):
        geometric_points.update(zip(*orbit_data))
        orbit_data = tuple(field.power(value, 5) for value in orbit_data)
    assert len(geometric_points) == 7*len(rows)
    columns, indices = [], []
    for i, (a, b) in enumerate(BASIS):
        monomial = field.mul(field.power(X, a), field.power(Y, b))
        for j in range(max(WEIGHTS)-2*(a+b)+1):
            columns.append(monomial)
            indices.append((i, j))
            monomial = field.mul(monomial, s)
    count = len(indices)
    packed = np.column_stack(columns+[g2, g3, g4])
    digits = np.concatenate([(packed//5**i) % 5 for i in range(7)])
    matrix = nmod_mat(*digits.shape, digits.ravel().tolist(), 5)
    echelon, rank = matrix.rref(inplace=True)
    assert rank == count == 2100 and all(echelon[i, i] == 1 for i in range(count))

    sections = []
    for k, weight in enumerate(WEIGHTS):
        coefficients = [[] for _ in BASIS]
        for row, (i, j) in enumerate(indices):
            value = int(echelon[row, count+k])
            assert not value or 2*sum(BASIS[i])+j <= weight
            coefficients[i].append(value)
        sections.append([nmod_poly(block, 5) for block in coefficients])
    print(f"Verified {len(rows)} degree-seven sample orbits and interpolation rank {rank}.")
    return sections


def verify(evaluations, emit_norms=None):
    if not __debug__:
        raise RuntimeError("run the total-zero verifier with Python assertions enabled")
    symbols, equations, pure = pure_relations()
    table = multiplication_table(symbols, equations)
    sections = recover_sections(evaluations, pure)
    zero = nmod_poly([], 5)
    norms = []
    for section in sections:
        matrix = [[sum((value*table[k, j][i] for k, value in enumerate(section)), zero)
                   for j in range(len(BASIS))] for i in range(len(BASIS))]
        norm = determinant(matrix)
        for value in range(5):
            fiber = nmod_mat([[int(f(value)) for f in row] for row in matrix], 5)
            assert int(fiber.det()) == int(norm(value))
        norms.append(norm)
    assert [norm.degree() for norm in norms] == [2014, 2064, 2112]
    one = nmod_poly([1], 5)
    assert norms[0].gcd(norms[1]) == one and norms[0].gcd(norms[2]) == one
    assert norms[1].gcd(norms[2]).degree() == 24
    export_bezout(norms, emit_norms)
    print("Norm degrees 2014, 2064, 2112. Verified a Bézout identity for the first pair.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("evaluations", type=Path)
    parser.add_argument("--emit-norms", type=Path, metavar="FILE",
                        help="write norm and Bézout coefficient arrays, constant term first")
    args = parser.parse_args()
    verify(args.evaluations, args.emit_norms)
