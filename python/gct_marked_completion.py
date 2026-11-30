"""Decompose the third-column completion fiber of a supplied level pair at five.

The default frame marks the corrected-diagonal hyperplane t2=2*t1. Over an
exact field of characteristic zero or five, call completion_fiber with six
edge entries per column and their SymPy field domain. The homogeneous edge
forms have h=1 on the affine chart. The free coordinates are the nonpivot
edges in order.
"""

import argparse
from dataclasses import dataclass
from math import comb, prod

import sympy as sp
from sympy.polys.agca.extensions import MonogenicFiniteExtension
from sympy.polys.matrices import DomainMatrix
from sympy.polys.rings import ring

from gct_collision_eliminant import monomials
from gct_permanent_plucker import pencil_coefficients
from gct_permanent_readout_graph import MARKED, graph_direction


F5 = sp.GF(5)
LINEAR = [(d - 1 - j, j, 1) for d in (2, 3, 4) for j in range(d)]
HIGHER = [(d - j - k, j, k) for d in (2, 3, 4) for k in range(2, d + 1)
          for j in range(d - k + 1)]
DEGREES = tuple(k for _, _, k in HIGHER)


@dataclass(frozen=True)
class CompletionFiber:
    pivot_rows: tuple
    pivot_columns: tuple
    pivot_determinant: object
    schur_constants: tuple
    edge_forms: tuple
    higher_forms: tuple

    @property
    def consistent(self):
        return not any(self.schur_constants)


def macaulay_test(forms):
    """Return (test degree, exact row rank, number of monomial columns).

    The ten forms are homogeneous in h and the free edges, of the declared
    third-parameter degrees even when a polynomial specializes to zero.
    A full rank is equivalent to an empty projective zero set. For a
    marked completion there is no geometric point at infinity, so the
    corank equals the dimension of the affine fiber algebra, counting
    multiplicities.
    """
    if len(forms) != len(DEGREES):
        raise ValueError("expected the ten higher pencil coefficients")
    algebra = forms[0].ring
    width = algebra.ngens
    degree = 1 + sum(d - 1 for d in sorted(DEGREES, reverse=True)[:width])
    columns = {power: j for j, power in enumerate(monomials(width, degree))}
    rows = {}
    for d, f in zip(DEGREES, forms):
        assert f.ring == algebra and all(sum(e) == d for e in f)
        if not f:
            continue
        for multiplier in monomials(width, degree - d):
            row = {}
            for exponents, value in f.items():
                column = tuple(a + b for a, b in zip(multiplier, exponents))
                row[columns[column]] = value
            rows[len(rows)] = row
    matrix = DomainMatrix.from_dod(rows, (len(rows), len(columns)), algebra.domain)
    return degree, len(matrix.rref(method="GJ")[1]), len(columns)


def completion_fiber(edge_pair, field=F5, readouts=MARKED):
    """Return an inconsistent affine system or an explicit Schur-pivot presentation.

    Columns are the first independent columns in the 9-by-6 coefficient
    matrix. Rows are the first independent rows on those columns. On the
    associated locally closed constant-rank chart their submatrix is a unit.
    """
    if not field.is_Field or not field.is_Exact or field.characteristic() not in (0, 5):
        raise ValueError("expected an exact field of characteristic zero or five")
    if len(edge_pair) != 2 or any(len(edges) != 6 for edges in edge_pair):
        raise ValueError("expected two columns of six edges in order 01,02,03,12,13,23")
    if len(readouts) != 3 or any(len(z) != 3 for z in readouts):
        raise ValueError("expected three 3-coordinate corrected readouts")
    if not DomainMatrix.from_list(readouts, field).charpoly_berk()[-1]:
        raise ValueError("the three prescribed readouts must form a basis")

    constants = ring((), field)[0]
    pair = [graph_direction(constants, list(map(constants, edges)), list(map(constants, z)))
            for edges, z in zip(edge_pair, readouts)]

    def column_values(edges):
        third = graph_direction(constants, list(map(constants, edges)), list(map(constants, readouts[2])))
        pencil = pencil_coefficients(constants, [*pair, third])
        if any(power[2] == 0 for power in pencil):
            raise ValueError("the supplied marked pair is not a level two-plane")
        return [pencil.get(power, constants.zero).get((), field.zero) for power in LINEAR]

    constant = column_values([0] * 6)
    unit_columns = [column_values([int(i == j) for j in range(6)]) for i in range(6)]
    matrix = DomainMatrix.from_list([[column[i] - constant[i] for column in unit_columns]
                                     for i in range(len(LINEAR))], field)
    columns = matrix.rref(method="GJ")[1]
    rows = matrix.extract(range(9), columns).transpose().rref(method="GJ")[1]
    block = matrix.extract(rows, columns)
    # Berkowitz works over the supplied residue field without polynomial-ring
    # exact division on its chosen representatives.
    determinant = (-1)**len(columns) * block.charpoly_berk()[-1]
    inverse = block.inv().to_list()
    free = [j for j in range(6) if j not in columns]
    algebra, h, *x = ring(["h", *(f"x{j}" for j in free)], field)
    entries = matrix.to_list()
    rhs = [algebra(constant[i]) * h + sum(algebra(entries[i][j]) * y for j, y in zip(free, x))
           for i in rows]
    edges = [algebra.zero] * 6
    for j, y in zip(free, x):
        edges[j] = y
    for j, row in zip(columns, inverse):
        edges[j] = -sum((algebra(c) * f for c, f in zip(row, rhs)), algebra.zero)
    residual = []
    for i, row in enumerate(entries):
        value = algebra(constant[i]) * h + sum(algebra(c) * f for c, f in zip(row, edges))
        scalar = value.get(h.LM, field.zero)
        assert value == algebra(scalar) * h
        if i not in rows:
            residual.append(scalar)
    if any(residual):
        return CompletionFiber(rows, columns, determinant, tuple(residual), (), ())

    directions = [graph_direction(algebra, list(map(algebra, e)), list(map(algebra, z)))
                  for e, z in zip(edge_pair, readouts)]
    directions.append(graph_direction(algebra, edges, [algebra(c) * h for c in readouts[2]]))
    pencil = pencil_coefficients(algebra, directions)
    assert all(k >= 2 for _, _, k in pencil)
    higher = tuple(pencil.get(power, algebra.zero) for power in HIGHER)
    return CompletionFiber(rows, columns, determinant, tuple(residual), tuple(edges), higher)


def verify():
    marked = completion_fiber(((0,2,0,0,0,3), (4,1,3,4,4,0)))
    assert len(marked.pivot_columns) == 6 and not marked.consistent
    print("The rational pair over t2=2*t1 lies in the inconsistent rank-six stratum.")

    # Two genuine level pairs over other marked readout planes exercise
    # consistent fibers of different ranks on the same coefficient family.
    controls = [
        (((1,0,4,0,0,0), (0,1,4,0,0,0)), ((0,2,0), (0,0,2), (1,0,0)), (5,6,7)),
        (((1,0,2,2,1,1), (0,1,2,2,1,1)), ((2,4,2), (2,2,4), (1,0,0)), (6,4,1)),
    ]
    for pair,readouts,(r,degree,count) in controls:
        fiber = completion_fiber(pair, readouts=readouts)
        assert fiber.consistent and len(fiber.pivot_columns) == r
        assert macaulay_test(fiber.higher_forms) == (degree, count, count)
    print("Actual consistent rank-five and rank-six controls have empty projective completions.")

    # The first-row-and-column level two-plane over the rationals.
    star_pair = ((1,0,-1,0,0,0), (0,1,-1,0,0,0))
    star = completion_fiber(star_pair, sp.QQ, readouts=((0,2,0), (0,0,2), (1,0,0)))
    assert star.consistent and star.pivot_rows == star.pivot_columns == tuple(range(5))
    assert star.pivot_determinant == -576
    h, x = star.edge_forms[0].ring.gens
    assert star.edge_forms == (-h/2-7*x, -h/2-7*x, -h-7*x, x, x, x)
    q2, q3 = [star.higher_forms[HIGHER.index((0,0,d))] for d in (2,3)]
    assert q2 == 8*h**2+192*h*x+1008*x**2 and q3-2*x*q2 == 96*x**3
    assert macaulay_test(star.higher_forms) == (6,7,7)
    print("The rational star-supported pair has pivot -576 and q3-2*x*q2 = 96*x³.")

    # Use the quadratic census encoding a+5b for a+b*theta, theta^2=2.
    theta = sp.Symbol("theta")
    field = MonogenicFiniteExtension(sp.Poly(theta**2-2, theta, modulus=5))
    def unpack(column):
        return [field(v % 5) + (v // 5)*field.generator for v in column]

    pair = (unpack((0,3,0,0,0,2)), unpack((11,1,12,23,11,2)))
    fiber = completion_fiber(pair, field)
    assert fiber.consistent and len(fiber.pivot_columns) == 6
    algebra = fiber.edge_forms[0].ring
    h, = algebra.gens
    assert fiber.edge_forms == tuple(algebra(c)*h for c in unpack((9,24,14,4,9,21)))
    assert fiber.higher_forms[HIGHER.index((0,2,2))] == h**2
    assert macaulay_test(fiber.higher_forms) == (4,1,1)
    print("A marked quadratic-field pair passes all linear equations and fails the t²w² coefficient.")

    for n,degree in enumerate((4,6,8,10,11)):
        algebra, *variables = ring([*(f"x{i}" for i in range(n)), "h"], F5)
        selected = sorted(range(len(DEGREES)), key=lambda i: DEGREES[i], reverse=True)[:n+1]
        forms = [algebra.zero]*len(DEGREES)
        for j,i in enumerate(selected):
            forms[i] = variables[j]**DEGREES[i]
        d, rank, cols = macaulay_test(forms)
        assert d == degree and rank == cols == comb(n+d, n)
        # Delete the power of h; the affine residual is a point thickened
        # by pure powers in the n other variables.
        forms[selected[-1]] = algebra.zero
        expected_length = prod(DEGREES[i] for i in selected[:-1])
        assert macaulay_test(forms)[1] == cols - expected_length
    print("Verified fiber-length controls 1, 4, 12, 36 and 108 at all five degree bounds.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pair", nargs=2, metavar=("FIRST", "SECOND"),
                        help="two comma-separated columns of six F5 edge entries on the marked plane")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("the completion checks require Python assertions")
    if args.pair is None:
        verify()
        return
    try:
        pair = [tuple(map(int, column.split(","))) for column in args.pair]
        fiber = completion_fiber(pair)
    except ValueError as error:
        parser.error(str(error))
    print(f"Pivot rows {fiber.pivot_rows}, pivot columns {fiber.pivot_columns} (zero-based).")
    if not fiber.consistent:
        print(f"Inconsistent unused rows: Schur constants {list(map(int, fiber.schur_constants))}.")
        return
    print("Homogeneous third-column edges (set h=1 on the affine chart):",
          *(str(f) for f in fiber.edge_forms), sep="\n")
    print("Homogeneous higher coefficients:", *(str(f) for f in fiber.higher_forms), sep="\n")
    d, rank, cols = macaulay_test(fiber.higher_forms)
    print(f"Degree {d}: Macaulay rank {rank}/{cols}. Completion fiber length: {cols-rank}.")


if __name__ == "__main__":
    main()
