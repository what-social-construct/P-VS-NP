"""Exclude geometric level three-planes through every F5-rational tangent direction at J4."""

from collections import Counter
from functools import partial
from itertools import product

import numpy as np
import sympy as sp
from sympy.polys.rings import ring

from gct_collision_direction import REPRESENTATIVE, projective_orbit, rational_level_lines
from gct_collision_f25_companion import (
    affine_companion_certificate, companion_certificate, pencil_coefficients as evaluated_pencil, rref,
)
from gct_permanent_plucker import OFF_DIAGONAL, PERMUTATIONS, pencil_coefficients
from gct_permanent_readout_graph import graph_direction


# Projective orbit size, then pure marked directions excluded by each test in order.
EXPECTED = {
    (0, 0, 1, 4): (6, 4, 0, 152, 4),
    (0, 1, 1, 3): (12, 2, 0, 120, 1),
    (1, 1, 1, 2): (4, 0, 3, 147, 0),
    (1, 1, 4, 4): (3, 8, 0, 136, 4),
    (1, 2, 3, 4): (6, 0, 0, 66, 3),
}


def normalize(vector):
    inverse = pow(next(x for x in vector if x), -1, 5)
    return tuple(inverse*x % 5 for x in vector)


def readout_orbits():
    points = {normalize(z) for z in product(range(5), repeat=4) if any(z) and sum(z) % 5 == 0}
    orbits = {}
    for r in sorted(points):
        orbit = {normalize(tuple(r[i] for i in perm)) for perm in PERMUTATIONS}
        orbits[min(orbit)] = orbit
    assert len(points) == 31 and set(orbits) == set(EXPECTED)
    assert sum(map(len, orbits.values())) == len(points)
    return points, orbits


def companion_readouts(r, points):
    """One q for each of the six projective directions in T/<r>."""
    covered = {r}
    result = []
    for q in sorted(points):
        if q not in covered:
            result.append(q)
            covered.update(normalize(tuple((a+i*b) % 5 for a, b in zip(q,r))) for i in range(5))
    assert covered == points and len(result) == 6
    return result


def graph_matrices(edges, readout):
    """Evaluate the inverse corrected-diagonal coordinates over the prime field in batches."""
    vertices = np.arange(4)
    i,j = np.array(OFF_DIAGONAL).T
    matrices = np.zeros((len(edges),4,4), dtype=np.int64)
    matrices[:,i,j] = matrices[:,j,i] = edges
    diagonal = (readout + 3*edges.sum(axis=1)[:,None] - 2*matrices.sum(axis=2)) % 5
    matrices[:,vertices,vertices] = diagonal
    assert np.all((2*matrices.sum(axis=2)-diagonal+4*diagonal.sum(axis=1)[:,None]) % 5 == readout)
    return matrices


def pure_directions(readout):
    edges = np.array(list(product(range(5),repeat=6)), dtype=np.int64)
    matrices = graph_matrices(edges, readout)
    valid = np.ones(len(edges),dtype=bool)
    for scalar in range(1,5):
        pencil = 1 + scalar*matrices
        values = sum(pencil[:,np.arange(4),perm].prod(axis=1) for perm in PERMUTATIONS)
        valid &= (values-24) % 5 == 0
    return zip(edges[valid], matrices[valid])


def companion_equations(marked, readout):
    """Eliminate the consistent affine polars; retain the equations and restored edges."""
    nodes = np.vstack((np.zeros(6,dtype=int), np.eye(6,dtype=int)))
    samples = evaluated_pencil(marked, graph_matrices(nodes, readout))
    polars = np.array([samples[i,1] for i in (1,2,3)])
    slopes = (polars[:,1:]-polars[:,:1]) % 5
    reduced, pivots = rref(np.column_stack((slopes, -polars[:,0] % 5)), 6)
    assert not np.any(reduced[len(pivots):,6])
    free = [j for j in range(6) if j not in pivots]
    algebra,*variables = ring([f"e{j}" for j in free], sp.GF(5), "grevlex")
    edges = dict(zip(free,variables))
    for i,pivot in enumerate(pivots):
        edges[pivot] = algebra(int(reduced[i,6])) - sum(int(reduced[i,j])*edges[j] for j in free)
    companion = graph_direction(algebra, [edges[j] for j in range(6)], readout[:3])
    fixed = {(i,j):algebra(int(marked[i,j])) for i in range(4) for j in range(i,4)}
    coefficients = pencil_coefficients(algebra,(fixed,companion))
    assert all(j >= 2 for _,j,_ in coefficients)
    return list(coefficients.values()), tuple(edges[j] for j in range(6))


def companion_unit_basis(marked, readout):
    """Check the reduced basis of the affine companion ideal."""
    equations, edges = companion_equations(marked, readout)
    basis = sp.groebner([f.as_expr() for f in equations], *edges[0].ring.symbols,
                        modulus=5, order="grevlex")
    return list(basis) == [1]


def exclusion(edges, marked, readouts):
    # Every vertex star projects a geometric level three-plane injectively.
    if any(all(e == 0 for edge,e in zip(OFF_DIAGONAL,edges) if v in edge) for v in range(4)):
        return "star"
    for q in readouts:
        certificate = affine_companion_certificate(marked, partial(graph_matrices, readout=q))
        if certificate:
            return certificate.kind
    for q in readouts:
        if companion_unit_basis(marked,q):
            return "Grobner"
    raise AssertionError(f"Unexcluded marked direction with edges {edges.tolist()}")


def verify():
    if not __debug__:
        raise RuntimeError("the certificate requires Python assertions")
    zero_lines = rational_level_lines()
    assert zero_lines == projective_orbit(REPRESENTATIVE) and len(zero_lines) == 24
    assert companion_certificate(REPRESENTATIVE) is not None
    total = len(zero_lines)
    points, orbits = readout_orbits()
    for r,orbit in orbits.items():
        readouts = companion_readouts(r,points)
        counts = Counter(exclusion(edges, marked, readouts) for edges,marked in pure_directions(r))
        columns = tuple(counts[kind] for kind in ("star","polar","degree-four","Grobner"))
        assert (len(orbit), *columns) == EXPECTED[r]
        total += len(orbit)*sum(columns)
        print(f"Readout {r}: orbit {len(orbit)}, {sum(columns)} pure directions; "
              f"star/polar/degree-four/Grobner {columns}.", flush=True)
    assert total == 3918
    print("Excluded geometric level three-planes through all 3,918 F5-rational level directions.")


if __name__ == "__main__":
    verify()
