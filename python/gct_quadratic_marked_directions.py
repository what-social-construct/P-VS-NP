"""Exclude F25 level directions whose nonzero projective readout is defined over F5."""

from collections import Counter
from functools import partial

import numpy as np

from gct_collision_f25_companion import affine_companion_certificate, pencil_coefficients, rref
from gct_marked_quadratic_pairs import ADD, INV, MUL, NEG, higher_unit_ideal, matrices, pure_columns
from gct_permanent_marked_readout import companion_readouts, readout_orbits
from gct_permanent_plucker import OFF_DIAGONAL, PERMUTATIONS


FROB = np.array([i % 5 + 5*((-(i//5)) % 5) for i in range(25)])
KINDS = ("star", "polar", "degree-four", "unit")
# Number of normalized pure columns, followed by counts of orbit representatives
# carrying each of the four certificates. The orbits fix the projective readout.
EXPECTED = {
    (0, 0, 1, 4): (16564, 3, 1, 2143, 0),
    (0, 1, 1, 3): (16631, 2, 1, 4225, 1),
    (1, 1, 1, 2): (16314, 1, 1, 1402, 0),
    (1, 1, 4, 4): (15906, 2, 0, 1046, 4),
    (1, 2, 3, 4): (16363, 0, 0, 2073, 2),
}


def marked_orbits(readout, columns):
    """Partition the pure columns by the projective stabilizer and Frobenius."""
    pivot = next(i for i, value in enumerate(readout) if value)
    stabilizer = []
    for perm in PERMUTATIONS:
        scale = readout[perm[pivot]]
        if scale and all(readout[perm[i]] == scale*z % 5 for i, z in enumerate(readout)):
            edges = [OFF_DIAGONAL.index(tuple(sorted((perm[i], perm[j]))))
                     for i, j in OFF_DIAGONAL]
            stabilizer.append((INV[scale], edges))
    remaining = set(map(tuple, columns.tolist()))
    assert len(remaining) == len(columns)
    for column in sorted(remaining):
        if column in remaining:
            edges = np.array(column)
            orbit = set()
            for scalar, perm in stabilizer:
                image = MUL[scalar, edges[perm]]
                orbit.update((tuple(image), tuple(FROB[image])))
            assert orbit <= remaining
            remaining.difference_update(orbit)
            yield edges, len(orbit)
    assert not remaining


def all_companion_readouts(r, points):
    """Represent the 26 projective directions in the two-dimensional readout quotient."""
    rational = [z[:3] for z in companion_readouts(r, points)]
    left, right = np.asarray(rational[:2])
    directions = rational + [tuple(ADD[left, MUL[h, right]]) for h in range(5, 25)]
    pivot = next(i for i, value in enumerate(r[:3]) if value)
    keys = set()
    for z in directions:
        reduced = ADD[z, NEG[MUL[z[pivot], list(r[:3])]]]
        assert np.any(reduced)
        keys.add(tuple(MUL[INV[reduced[np.flatnonzero(reduced)[0]]], reduced]))
    assert len(keys) == len(directions) == 26
    return directions


def companion_unit_basis(marked, readout):
    """Eliminate the binary polars and test the higher equations over F25."""
    def evaluate(edges):
        return pencil_coefficients(marked, matrices(edges, readout))

    samples = evaluate(np.vstack((np.zeros(6, dtype=int), np.eye(6, dtype=int))))
    polar = np.array([samples[i, 1] for i in (1, 2, 3)])
    slopes = ADD[polar[:, 1:], NEG[polar[:, :1]]]
    reduced, pivots = rref(np.column_stack((slopes, NEG[polar[:, 0]])), 6)
    assert not np.any(reduced[len(pivots):, 6])  # The cheaper test handles inconsistencies.
    return higher_unit_ideal(reduced, pivots, evaluate)


def certificate(edges, readout, companions):
    if any(all(e == 0 for edge, e in zip(OFF_DIAGONAL, edges) if v in edge) for v in range(4)):
        return "star"
    marked = matrices(edges[None, :], readout[:3])[0]
    for q in companions:
        proof = affine_companion_certificate(marked, partial(matrices, readout=q))
        if proof:
            return proof.kind
    for q in companions:
        if companion_unit_basis(marked, q):
            return "unit"
    raise AssertionError(f"No obstruction found for {edges.tolist()} at {readout}")


def verify():
    if not __debug__:
        raise RuntimeError("the certificate requires Python assertions")
    points, orbits = readout_orbits()
    total = 0
    for r, orbit in orbits.items():
        columns = pure_columns(r[:3])
        companions = all_companion_readouts(r, points)
        profile = Counter()
        size = 0
        for edges, multiplicity in marked_orbits(r, columns):
            profile[certificate(edges, r, companions)] += 1
            size += multiplicity
        assert size == len(columns)
        counts = tuple(profile[kind] for kind in KINDS)
        assert (size, *counts) == EXPECTED[r]
        total += len(orbit)*size
        print(f"Readout {r}: {len(orbit)} readouts, {size} directions per readout, "
              f"{sum(counts)} representatives with certificate counts {counts}.", flush=True)
    assert total == 510108
    print("Excluded all 510,108 quadratic directions with nonzero prime-field projective readout.")


if __name__ == "__main__":
    verify()
