"""Present the injective permanent branch as a graph over its corrected readout at five."""

import argparse
from itertools import combinations_with_replacement, product
import sys

import numpy as np
import sympy as sp
from sympy.polys.rings import ring

from gct_permanent_extensions import COORDINATES, level_two_planes, reduced_rows, tangent_matrices
from gct_permanent_plucker import (
    OFF_DIAGONAL, corrected_diagonal, edge_metric, pencil_coefficients, write_msolve_system,
)


# Each triple gives z0,z1,z2 in vertex order. The fourth entry is minus their sum.
STANDARD = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
MARKED = ((1, 0, 0), (0, 1, 2), (0, 0, 1))


def graph_direction(algebra, edges, readout):
    """Restore the ordinary diagonal from the six edges and the corrected diagonal."""
    direction = dict(zip(OFF_DIAGONAL, edges))
    total = sum(edges, algebra.zero)
    target = (*readout, -sum(readout))
    for v in range(4):
        incident = sum((direction[e] for e in OFF_DIAGONAL if v in e), algebra.zero)
        direction[v, v] = target[v] - 2*incident + total/2
    assert tuple(corrected_diagonal(direction)) == tuple(map(algebra, target))
    return direction


def chart(mode):
    """Generate the full graph, its marked pair, or that pair with a first-order lift."""
    readouts = {"full": STANDARD, "pair": MARKED[:2], "first-order": MARKED}[mode]
    names = [f"{column}{i}{j}" for column in "abc"[:len(readouts)] for i, j in OFF_DIAGONAL]
    algebra, *variables = ring(names, sp.GF(5), "grevlex")
    directions = [graph_direction(algebra, variables[6*k:6*k+6], z) for k, z in enumerate(readouts)]
    coefficients = pencil_coefficients(algebra, directions)
    for i, j in combinations_with_replacement(range(len(directions)), 2):
        x, y = directions[i], directions[j]
        edge_gram = sum(edge_metric(e, f)*x[e]*y[f] for e, f in product(OFF_DIAGONAL, repeat=2))
        z, w = readouts[i], readouts[j]
        diagonal_gram = sum(a*b for a, b in zip(z, w)) + sum(z)*sum(w)
        power = tuple(int(k == i)+int(k == j) for k in range(3))
        assert coefficients[power] == (1 if i == j else 2)*(edge_gram-diagonal_gram)
    if mode == "first-order":
        coefficients = {powers: p for powers, p in coefficients.items() if powers[2] <= 1}
        for powers, p in coefficients.items():
            assert all(sum(exponents[12:]) <= powers[2] for exponents in p)
    assert len(coefficients) == {"full": 31, "pair": 12, "first-order": 21}[mode]
    return names, list(coefficients.values())


def verify_marked_fiber():
    """Find every prime-field pair over z2=2*z1 and test its first-order lift."""
    planes = level_two_planes()
    matrices = tangent_matrices(planes)
    diagonal = np.diagonal(matrices, axis1=-2, axis2=-1)
    readouts = (2*matrices.sum(axis=-1) - diagonal + 4*diagonal.sum(axis=-1)[..., None]) % 5
    assert all(len(reduced_rows(z)[1]) == 2 for z in readouts)
    mask = np.all((readouts[:, :, 2] - 2*readouts[:, :, 1]) % 5 == 0, axis=1)
    assert np.count_nonzero(mask) == 1
    readout = readouts[mask][0]
    change, pivots = reduced_rows(np.column_stack((readout[:, :2], np.eye(2, dtype=int))))
    assert pivots == [0, 1]
    pair = change[:, 2:] @ planes[mask][0] % 5
    edges = pair[:, [COORDINATES.index(e) for e in OFF_DIAGONAL]]
    assert edges.tolist() == [[0, 2, 0, 0, 0, 3], [4, 1, 3, 4, 4, 0]]

    names = [f"c{i}{j}" for i, j in OFF_DIAGONAL]
    algebra, *variables = ring(names, sp.GF(5), "grevlex")
    directions = [graph_direction(algebra, [algebra(int(e)) for e in column], z)
                  for column, z in zip(edges, MARKED)]
    directions.append(graph_direction(algebra, variables, MARKED[2]))
    coefficients = pencil_coefficients(algebra, directions)
    assert all(powers[2] for powers in coefficients)
    # Order the linear coefficients by permanent degree, then increasing power of t.
    linear = [coefficients.get((d-1-j, j, 1), algebra.zero) for d in (2, 3, 4) for j in range(d)]
    rows = []
    for p in linear:
        assert all(sum(powers) <= 1 for powers in p)
        rows.append([int(p.get(v.LM, 0)) for v in variables] + [int(p.get((0,)*6, 0))])
    augmented = np.array(rows, dtype=int) % 5
    assert len(reduced_rows(augmented[:, :6])[1]) == 6
    indices = reduced_rows(augmented.T)[1]
    assert len(indices) == 7
    minor = int(sp.Matrix(augmented[indices].tolist()).det()) % 5
    assert indices == [0, 1, 2, 3, 4, 6, 8] and minor == 3
    multipliers = (1, 2, 3, 2, 2, 0, 1, 0, 3)
    assert sum(a*f for a, f in zip(multipliers, linear)) == algebra.one
    print(f"All {len(planes)} rational two-planes have rank-two corrected readout.")
    print(f"The unique rational marked pair has edge columns {edges.tolist()}.")
    print(f"Third-column ranks 6 and 7; augmented rows {indices} have determinant {minor} modulo 5.")
    print(f"Verified the identity for one with coefficient multipliers {multipliers}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit", choices=("full", "pair", "first-order"),
                        help="write the indicated ideal over F5 in msolve format")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("the readout checks require Python assertions")
    if args.emit:
        write_msolve_system(*chart(args.emit), sys.stdout)
    else:
        verify_marked_fiber()
