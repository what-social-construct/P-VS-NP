"""Exclude geometric completions of F25-marked pairs over all F5-defined readout planes."""

from collections import Counter
from functools import lru_cache

import numpy as np
import sympy as sp
from sympy.polys.rings import ring

from gct_collision_cubic_field import coefficients_by_last_variable, horner
from gct_collision_f25 import evaluate_batch
from gct_collision_f25_companion import (
    ADD, COMPANION_INVERSE, INV, MUL, NEG, NODES, evaluation_inverse, interpolate,
    monomial_values, rref, simplex,
)
from gct_permanent_frobenius import field_sum
from gct_permanent_marked_readout import readout_orbits
from gct_permanent_plucker import OFF_DIAGONAL, PERMUTATIONS, pencil_coefficients
from gct_permanent_readout_graph import MARKED, graph_direction


# a+b*theta is stored as a+5*b, where theta^2=2.
ADD = ADD.astype(np.uint8)
MUL = MUL.astype(np.uint8)
ELEMENTS = np.arange(25, dtype=np.uint8)


def pure_columns(readout):
    """Solve the quadratic in the last edge and filter the cubic and quartic."""
    algebra, *edges = ring("a,b,c,d,e,f", sp.GF(5), "grevlex")
    coefficients = pencil_coefficients(algebra, [graph_direction(algebra, edges, readout)])
    q2, q3, q4 = (coefficients[d, 0, 0] for d in (2, 3, 4))
    return pure_columns_from_equations(q2, q3, q4)


def pure_columns_from_equations(q2, q3, q4, encode=lambda value: int(value) % 5):
    """Enumerate the six-edge locus of the three specialized pure forms."""
    assert q2.degrees()[-1] == 1
    constant, slope = coefficients_by_last_variable(q2, encode)
    cubic = coefficients_by_last_variable(q3, encode)
    grid = np.ix_(*(ELEMENTS for _ in range(4)))
    blocks = []
    for first in range(25):
        prefix = (first, *grid)
        a = horner(slope, prefix, ADD, MUL)
        b = horner(constant, prefix, ADD, MUL)
        last = MUL[INV[a], NEG[b]]
        regular = np.nonzero((a != 0) & (horner(cubic, (*prefix, last), ADD, MUL) == 0))
        regular_count = len(regular[0])
        candidates = np.array([np.full(regular_count, first), *regular, last[regular]], dtype=np.uint8)

        # If the whole affine quadratic vanishes, retain all 25 choices of last edge.
        exceptional = np.nonzero((a == 0) & (b == 0))
        exceptional_count = len(exceptional[0])
        if exceptional_count:
            expanded = np.array([
                np.full(25*exceptional_count, first),
                *(np.repeat(column, 25) for column in exceptional),
                np.tile(ELEMENTS, exceptional_count),
            ], dtype=np.uint8)
            candidates = np.column_stack((candidates,
                                          expanded[:, evaluate_batch(q3, expanded, ADD, MUL, encode) == 0]))
        retained = candidates[:, evaluate_batch(q4, candidates, ADD, MUL, encode) == 0]
        assert not np.any(evaluate_batch(q2, retained, ADD, MUL, encode))
        blocks.append(retained.T)
    return np.vstack(blocks)


def matrices(edges, readout):
    """Restore the tangent matrices with the prescribed corrected diagonal."""
    result = np.zeros((len(edges), 4, 4), dtype=np.uint8)
    for column, (i, j) in enumerate(OFF_DIAGONAL):
        result[:, i, j] = result[:, j, i] = edges[:, column]
    half = MUL[3, field_sum(ADD, edges.T)]
    for i, z in enumerate((*readout, NEG[field_sum(ADD, readout)])):
        incident = field_sum(ADD, result[:, i, :].T)
        result[:, i, i] = ADD[z, ADD[half, MUL[3, incident]]]
    return result


def permanent(batch):
    """Evaluate the original permanent on an arbitrary batch of matrices."""
    return field_sum(ADD, (
        MUL[MUL[batch[..., 0, i], batch[..., 1, j]], MUL[batch[..., 2, k], batch[..., 3, l]]]
        for i, j, k, l in PERMUTATIONS
    ))


def first_column_polars(left, readouts):
    """Evaluate the seven affine coefficients of each first polar on the left columns."""
    left_names = tuple(f"x{i}" for i in range(6))
    names = (*left_names, *(f"y{i}" for i in range(6)))
    pair_ring, *edges = ring(names, sp.GF(5), "grevlex")
    left_ring, *_ = ring(left_names, sp.GF(5), "grevlex")
    coefficients = pencil_coefficients(pair_ring, [
        graph_direction(pair_ring, edges[:6], readouts[0]),
        graph_direction(pair_ring, edges[6:], readouts[1]),
    ])
    polars = []
    for d in (2, 3, 4):
        terms = [{} for _ in range(7)]
        for powers, value in coefficients[d-1, 1, 0].items():
            right_powers = powers[6:]
            assert sum(right_powers) <= 1
            slot = right_powers.index(1) if any(right_powers) else 6
            terms[slot][powers[:6]] = value
        polars.append(np.column_stack([
            evaluate_batch(left_ring.from_dict(block), left.T, ADD, MUL) if block
            else np.zeros(len(left), dtype=np.uint8) for block in terms
        ]))
    return polars


def polar_pair_batches(right, polars):
    """Yield index pairs passing all three mixed polar equations, with intermediate counts."""
    real = (right % 5).T.astype(np.float32)
    imag = (right // 5).T.astype(np.float32)
    for start in range(0, len(polars[0]), 32):
        block = polars[0][start:start+32]
        a = (block[:, :6] % 5).astype(np.float32)
        b = (block[:, :6] // 5).astype(np.float32)
        # All dot products are nonnegative integer sums, and each combined
        # coordinate is <= 6*3*4^2+4. All operations before reduction are exact.
        real_value = (a @ real + 2*(b @ imag)).astype(np.int16) + block[:, 6, None] % 5
        imag_value = (a @ imag + b @ real).astype(np.int16) + block[:, 6, None] // 5
        i, j = np.nonzero((real_value % 5 == 0) & (imag_value % 5 == 0))
        i += start
        counts = [len(i)]
        for k in (1, 2):
            value = polars[k][i, 6].copy()
            for h in range(6):
                value = ADD[value, MUL[polars[k][i, h], right[j, h]]]
            i, j = i[value == 0], j[value == 0]
            counts.append(len(i))

        yield i, j, counts


def marked_pairs(left, right, readouts=MARKED, polars=None):
    """Match mixed polars and impose the remaining binary pencil equations."""
    if polars is None:
        polars = first_column_polars(left, readouts)
    counts = np.zeros(3, dtype=np.int64)
    pairs = []
    for i, j, batch_counts in polar_pair_batches(right, polars):
        counts += batch_counts
        x, y = matrices(left[i], readouts[0]), matrices(right[j], readouts[1])
        for scalar in (1, 2, 3):
            direction = ADD[x, MUL[scalar, y]]
            keep = permanent(direction) == 0
            i, j, x, y, direction = i[keep], j[keep], x[keep], y[keep], direction[keep]
            keep = permanent(ADD[1, direction]) == 4
            i, j, x, y = i[keep], j[keep], x[keep], y[keep]
        pairs.extend((left[u], right[v]) for u, v in zip(i, j))
    if readouts == MARKED:
        assert counts.tolist() == [11039106, 442035, 17790]
    return pairs


def marked_pair_algebra(pairs):
    """Interpolate every edge in the separating coordinate T=b01 and factor its relation."""
    coordinates = np.asarray(pairs).reshape(-1, 12)
    roots = coordinates[:, 6]
    assert len(set(map(int, roots))) == len(roots) == 7
    powers = [np.ones_like(roots)]
    for _ in range(1, len(roots)):
        powers.append(MUL[powers[-1], roots])
    vandermonde = np.column_stack(powers)
    reduced, pivots = rref(np.column_stack((vandermonde, coordinates)), len(roots))
    assert len(pivots) == len(roots)
    coefficients = reduced[:, len(roots):]
    assert np.all(coefficients < 5)
    reconstructed = field_sum(ADD, (MUL[powers[j][:, None], row]
                                    for j, row in enumerate(coefficients)))
    assert np.array_equal(coordinates, reconstructed)

    # Each tuple lists coefficients of a monic factor in ascending order.
    factors = ((1, 1), (3, 3, 1), (1, 4, 1), (2, 4, 1))
    variable = sp.Symbol("T")
    components = {}
    for factor in factors:
        polynomial = sp.Poly.from_list(list(reversed(factor)), variable, modulus=5)
        assert polynomial.is_irreducible
        values = np.zeros_like(roots)
        for coefficient in reversed(factor):
            values = ADD[MUL[values, roots], coefficient]
        indices = tuple(map(int, np.flatnonzero(values == 0)))
        assert len(indices) == polynomial.degree()
        components[factor] = indices
    assert sorted(i for indices in components.values() for i in indices) == list(range(7))
    return components


def coefficients_at_pair(x, y, third):
    """Interpolate the ternary permanent at the 35 degree-four simplex nodes."""
    s, t, w = np.asarray(NODES).T
    base = ADD[MUL[s[:, None, None], x], MUL[t[:, None, None], y]]
    pencil = ADD[1, ADD[base, MUL[w[:, None, None], third[:, None, :, :]]]]
    values = interpolate(permanent(pencil), COMPANION_INVERSE)
    return dict(zip(NODES, values.T))


@lru_cache(None)
def free_nodes(dimension):
    nodes = simplex(dimension)
    return nodes, evaluation_inverse(monomial_values(nodes))


def higher_unit_ideal(reduced, pivots, evaluate):
    """Test the higher binary or ternary coefficients on the polar solution space."""
    free = [j for j in range(6) if j not in pivots]
    nodes, inverse = free_nodes(len(free))
    edges = np.zeros((len(nodes), 6), dtype=np.uint8)
    edges[:, free] = nodes
    for i, pivot in enumerate(pivots):
        terms = (MUL[reduced[i, j], edges[:, j]] for j in free)
        edges[:, pivot] = ADD[reduced[i, 6], NEG[field_sum(ADD, terms)]]
    values = evaluate(edges)
    assert all(not np.any(v) for powers, v in values.items() if powers[-1] == 1)
    parameters = sp.symbols(f"v:{len(free)}")
    theta = sp.Symbol("theta")
    generators = [theta**2-2]
    for powers, column in values.items():
        if powers[-1] < 2:
            continue
        polynomial = {}
        for exponent, code in zip(nodes, interpolate(column, inverse)):
            if code:
                assert sum(exponent) <= powers[-1]
                # F25 = F5[theta]/(theta^2-2), with constant coefficient first.
                polynomial[(*exponent, 0)] = int(code) % 5
                polynomial[(*exponent, 1)] = int(code) // 5
        if polynomial:
            generators.append(sp.Poly.from_dict(polynomial, (*parameters, theta),
                                                modulus=5).as_expr())
    basis = sp.groebner(generators, *parameters, theta, modulus=5, order="grevlex")
    return list(basis) == [1]


def classify_completion(evaluate, check_marked_coefficient=False):
    """Classify a ternary coefficient system in six affine third-column coordinates over F25."""
    samples = np.vstack((np.zeros(6, dtype=int), np.eye(6, dtype=int)))
    values = evaluate(samples)
    assert all(np.all(v == (4 if powers == (0, 0, 0) else 0))
               for powers, v in values.items() if powers[2] == 0)
    raw = np.stack([values[d-1-j, j, 1] for d in (2, 3, 4) for j in range(d)])
    augmented = np.column_stack((ADD[raw[:, 1:], NEG[raw[:, :1]]], NEG[raw[:, 0]]))
    reduced, pivots = rref(augmented, 6)
    rank = len(pivots)
    if np.any(reduced[rank:, 6]):
        return rank, "inconsistent"
    if rank < 6:
        if higher_unit_ideal(reduced, pivots, evaluate):
            return rank, "unit"
        return rank, "survives"

    values = evaluate(reduced[:6, 6].reshape(1, 6))
    assert all(v[0] == 0 for powers, v in values.items() if powers[2] == 1)
    if check_marked_coefficient:
        assert values[0, 2, 2][0] == 1
    if any(v[0] for powers, v in values.items() if powers[2] >= 2):
        return rank, "higher"
    return rank, "survives"


def completion_profile(left, right, readouts=MARKED):
    """Test one fixed pair over the algebraic closure, returning rank and certificate kind."""
    x = matrices(left[None, :], readouts[0])[0]
    y = matrices(right[None, :], readouts[1])[0]
    def evaluate(edges):
        return coefficients_at_pair(x, y, matrices(edges, readouts[2]))

    return classify_completion(evaluate, check_marked_coefficient=(readouts == MARKED))


# Chosen frames (two spanning columns and a complement) for the five rational
# readout hyperplane orbits. The middle representative is the original H.
RATIONAL_FRAMES = {
    (0, 0, 1, 4): ((0, 1, 2), (1, 0, 2), (1, 0, 0)),
    (0, 1, 1, 3): MARKED,
    (1, 1, 1, 2): ((0, 1, 4), (1, 0, 4), (1, 0, 0)),
    (1, 1, 4, 4): ((0, 0, 1), (1, 4, 0), (1, 0, 0)),
    (1, 2, 3, 4): ((0, 1, 3), (1, 0, 2), (1, 0, 0)),
}

# Counts in order: rank six inconsistent; rank six unique higher obstruction;
# rank five inconsistent; rank five affine-line residual is the unit ideal.
PROFILE_ORDER = ((6, "inconsistent"), (6, "higher"), (5, "inconsistent"), (5, "unit"))
EXPECTED_PROFILES = {
    (0, 0, 1, 4): (8, 24, 0, 8),
    (0, 1, 1, 3): (3, 4, 0, 0),
    (1, 1, 1, 2): (12, 11, 7, 4),
    (1, 1, 4, 4): (24, 16, 0, 0),
    (1, 2, 3, 4): (6, 0, 0, 0),
}


def verify():
    if not __debug__:
        raise RuntimeError("the certificate requires Python assertions")
    assert MUL[5, 5] == 2
    points, orbits = readout_orbits()
    assert set(RATIONAL_FRAMES) == set(orbits)
    columns = lru_cache(None)(pure_columns)
    frobenius = np.array([i % 5 + 5*((-(i//5)) % 5) for i in range(25)])
    total = 0
    line_counts = Counter()
    for representative, frame in RATIONAL_FRAMES.items():
        # The dot product identifies readout hyperplanes with projective
        # traceless normals since four is nonzero in the ground field.
        _, pivots = rref(np.asarray(frame), 3)
        assert len(pivots) == 3
        normals = {r for r in points
                   if all(sum((a-r[3])*b for a, b in zip(r, z)) % 5 == 0 for z in frame[:2])}
        assert len(normals) == 1 and normals <= orbits[representative]
        left, right = (columns(z) for z in frame[:2])
        if frame == MARKED:
            assert (len(left), len(right)) == (16564, 16631)
        pairs = marked_pairs(left, right, frame)
        encoded = {tuple(np.concatenate(pair)) for pair in pairs}
        assert len(encoded) == len(pairs)
        assert all(tuple(frobenius[list(pair)]) in encoded for pair in encoded)
        profile = Counter()
        original = Counter()
        orbit_size = len(orbits[representative])
        kinds = []
        for x, y in pairs:
            # The six representatives exhaust the base-field lines of this readout H.
            rational_lines = int(np.all(y < 5)) + sum(
                bool(np.all(ADD[x, MUL[s, y]] < 5)) for s in range(5))
            rank, kind = completion_profile(x, y, frame)
            kinds.append(kind)
            profile[rank, kind] += 1
            original[rational_lines, kind] += 1
            line_counts[rational_lines] += orbit_size
        expected = dict(zip(PROFILE_ORDER, EXPECTED_PROFILES[representative]))
        assert dict(profile) == {key: value for key, value in expected.items() if value}
        if frame == MARKED:
            assert original == {(6, "inconsistent"): 1, (0, "inconsistent"): 2, (1, "higher"): 4}
            components = marked_pair_algebra(pairs)
            assert [{kinds[i] for i in indices} for indices in components.values()] == [
                {"inconsistent"}, {"higher"}, {"higher"}, {"inconsistent"}]
            print("The seven marked pairs have reduced coordinate algebra F5 x F25 x F25 x F25.")
        total += orbit_size*len(pairs)
        print(f"Normal orbit {representative}: {orbit_size} planes, "
              f"{len(pairs)} marked pairs per plane; profile {tuple(profile[p] for p in PROFILE_ORDER)}.",
              flush=True)
    assert total == 616 and line_counts == {0: 280, 1: 180, 6: 156}
    print("All 616 geometric completion fibers above the 31 rational readout planes are empty.")


if __name__ == "__main__":
    verify()
