"""Test the F25-rational vertex quotient of the full order-four level-plane scheme."""

from collections import Counter
from functools import lru_cache
from itertools import permutations, product

import numpy as np
from sympy.polys.rings import ring

from gct_collision_f25 import evaluate_batch
from gct_collision_f25_companion import evaluation_inverse, interpolate, monomial_values, simplex
from gct_collision_quadratic_quotient import EDGES, TWISTS, pure_twist_polynomials, twisted_edge_basis
from gct_marked_quadratic_pairs import (
    ADD, MUL, PROFILE_ORDER, classify_completion, polar_pair_batches, pure_columns_from_equations,
)
from gct_quadratic_readout_orbits import coefficient_field, encode_coefficient


def sum_in(field, values):
    total = 0
    for value in values:
        total = field.add(total, value)
    return total


def splitting_rank(field, matrix):
    """Row rank in the labeled splitting field."""
    rows = matrix.copy()
    rank = 0
    for column in range(rows.shape[1]):
        support = np.flatnonzero(rows[rank:, column])
        if support.size:
            index = rank + support[0]
            rows[[rank, index]] = rows[[index, rank]]
            normalized = field.mul(rows[rank], field.power(rows[rank, column], field.order-2))
            multiples = field.mul(field.mul(4, rows[rank+1:, column, None]), normalized)
            rows[rank+1:] = field.add(rows[rank+1:], multiples)
            rank += 1
    return rank


def vertex_basis(field, perm):
    """A basis of the trace-zero readouts fixed under twisted 25th power."""
    rows = []
    pending = set(range(4))
    while pending:
        cycle = [min(pending)]
        while perm[cycle[-1]] != cycle[0]:
            cycle.append(perm[cycle[-1]])
        pending.difference_update(cycle)
        generator = field.exp[(field.order-1)//(25**len(cycle)-1)]
        for exponent in range(len(cycle)):
            row = np.zeros(4, dtype=np.int32)
            seed = field.power(generator, exponent)
            for vertex in cycle:
                row[vertex] = seed
                seed = field.power(seed, 25)
            rows.append(row)
    rows = np.array(rows)
    traces = sum_in(field, rows.T)
    pivot = np.flatnonzero(traces)[0]
    assert np.all(field.restrict[traces] >= 0)
    assert splitting_rank(field, rows) == 4
    scales = field.mul(4, field.mul(traces, field.power(traces[pivot], field.order-2)))
    basis = np.delete(field.add(rows, field.mul(scales[:, None], rows[pivot])), pivot, axis=0)
    assert not np.any(sum_in(field, basis.T))
    assert np.array_equal(field.power(basis, 25), basis[:, perm])
    assert splitting_rank(field, basis) == 3
    return basis


def isotropic_last(field, basis):
    """Choose an invertible basis change making the pure quadratic affine in the last edge."""
    quadratic = pure_twist_polynomials(field, basis)[0]
    # A quadratic on three variables over a finite field has a nonzero zero.
    candidates = [(1, i, j) for i, j in product(range(25), repeat=2)]
    candidates += [(0, 1, j) for j in range(25)] + [(0, 0, 1)]
    for coordinates in candidates:
        x = (*coordinates, 0, 0, 0)
        value = 0
        for powers, coefficient in quadratic.items():
            term = coefficient
            for j, degree in enumerate(powers):
                for _ in range(degree):
                    term = MUL[term, x[j]]
            value = ADD[value, term]
        if value == 0:
            pivot = next(j for j in range(3) if x[j])
            vector = field.linear_combination(basis, np.array([x]))[:, 0]
            return np.vstack((np.delete(basis, pivot, axis=0), vector))
    raise AssertionError("no isotropic edge found")


def matrices(field, basis, coordinates, readout):
    """Reconstruct all symmetric entries in the splitting field, shape [4, 4, batch]."""
    edges = field.linear_combination(basis, coordinates)
    half = field.mul(3, sum_in(field, edges))
    result = np.zeros((4, 4, edges.shape[1]), dtype=np.int32)
    for (i, j), edge in zip(EDGES, edges):
        result[i, j] = result[j, i] = edge
    for i in range(4):
        result[i, i] = field.add(readout[i], field.add(half, field.mul(3, sum_in(field, result[i]))))
    return result


def permanent(field, matrix):
    return sum_in(field, (
        field.mul(field.mul(matrix[0, i], matrix[1, j]), field.mul(matrix[2, k], matrix[3, l]))
        for i, j, k, l in permutations(range(4))
    ))


@lru_cache(None)
def nodes_and_inverse(n):
    nodes = simplex(n)
    return np.asarray(nodes, dtype=np.int32), evaluation_inverse(monomial_values(nodes))


def homogeneous_values(field, marked):
    """Recover the quadratic, cubic and quartic in per(J + lambda B)."""
    values = np.stack([field.restrict[permanent(field, field.add(1, field.mul(i, marked)))]
                       for i in range(5)], axis=1)
    assert np.all(values >= 0)
    coefficients = interpolate(values, nodes_and_inverse(1)[1]).T
    assert np.all(coefficients[0] == 4) and not np.any(coefficients[1])
    return coefficients[2:]


def forms_and_polars(field, basis, r, s):
    """Interpolate q_d on D(x, r+t*s). Extract the pure forms and the t derivatives at 0."""
    nodes, inv = nodes_and_inverse(7)
    readout = field.add(r[:, None], field.mul(s[:, None], nodes[:, 6]))
    marked = matrices(field, basis, nodes[:, :6], readout)
    values = homogeneous_values(field, marked)
    coefficient_domain, elements = coefficient_field()
    algebra, *edges = ring("a,b,c,d,e,f", coefficient_domain)
    forms, polars = [], []
    for degree, row in enumerate(interpolate(values, inv), 2):
        assert all(sum(m) <= degree for m, v in zip(nodes, row) if v)
        pure, constant = [algebra.from_dict({tuple(m[:6]): elements[v] for m, v in zip(nodes, row)
                                             if v and m[6] == k}) for k in (0, 1)]
        forms.append(pure)
        polars.append([pure.diff(edge) for edge in edges] + [constant])
    # Check both the constant and mixed coefficients at nonsimplex F25 inputs
    # against the original labeled permanent with both pencil parameters free.
    x = np.array([[(i+3)*(j+2) % 25 for j in range(6)] for i in range(12)])
    y = np.array([[(i+5)*(j+1) % 25 for j in range(6)] for i in range(12)])
    first = matrices(field, basis, x, r[:, None])
    second = matrices(field, basis, y, s[:, None])
    binary = np.array([homogeneous_values(field, field.add(first, field.mul(i, second)))
                       for i in range(5)])
    binary = interpolate(binary.transpose(1, 2, 0), nodes_and_inverse(1)[1])
    for form, gradient, coefficients in zip(forms, polars, binary):
        assert np.array_equal(evaluate_batch(form, x.T, ADD, MUL, encode_coefficient),
                              coefficients[:, 0])
        slopes = [evaluate_batch(f, x.T, ADD, MUL, encode_coefficient) for f in gradient]
        directional = slopes[-1]
        for coefficient, edge in zip(slopes[:6], y.T):
            directional = ADD[directional, MUL[coefficient, edge]]
        assert np.array_equal(directional, coefficients[:, 1])
    return forms, polars


def columns(forms):
    return pure_columns_from_equations(*forms, encode=encode_coefficient)


def pair_indices(field, basis, r, s):
    left_forms, derivatives = forms_and_polars(field, basis, r, s)
    right_forms, _ = forms_and_polars(field, basis, s, r)
    left, right = columns(left_forms), columns(right_forms)
    polars = [np.column_stack([evaluate_batch(f, left.T, ADD, MUL, encode_coefficient) for f in row])
              for row in derivatives]
    pairs = []
    for i, j, _ in polar_pair_batches(right, polars):
        x = matrices(field, basis, left[i], r[:, None])
        y = matrices(field, basis, right[j], s[:, None])
        for scalar in (1, 2, 3):
            d = field.add(x, field.mul(scalar, y))
            ok = (permanent(field, d) == 0) & (permanent(field, field.add(1, d)) == 4)
            i, j, x, y = i[ok], j[ok], x[:, :, ok], y[:, :, ok]
        pairs.extend(zip(i, j))
    assert len(set(pairs)) == len(pairs)
    return left, right, pairs


def complete(field, basis, u, x, y):
    """Test all geometric third columns above u, including complementary readouts over extensions."""
    nodes, inv = nodes_and_inverse(3)
    s, t, w = nodes.T
    fixed = field.add(field.mul(x[:, :, None], s), field.mul(y[:, :, None], t))

    def coefficients(edges):
        third = matrices(field, basis, edges, u[:, None])
        matrix = field.add(1, field.add(fixed[:, :, :, None], field.mul(w[:, None], third[:, :, None, :])))
        values = field.restrict[permanent(field, matrix)]
        assert np.all(values >= 0)
        return dict(zip(map(tuple, nodes), interpolate(values.T, inv).T))

    return classify_completion(coefficients)


# Pure columns on the first two readouts, followed by completion outcomes
# ordered as in the untwisted marked-pair verifier (PROFILE_ORDER).
EXPECTED = {
    (0, 1, 2, 3): (16564, 16564, (12, 11, 7, 4)),
    (1, 0, 2, 3): (15852, 15493, (0, 3, 3, 2)),
    (1, 0, 3, 2): (15164, 16070, (0, 0, 0, 0)),
    (0, 2, 3, 1): (16083, 15483, (0, 0, 0, 0)),
    (1, 2, 3, 0): (15546, 15523, (0, 0, 0, 0)),
}


def verify():
    if not __debug__:
        raise RuntimeError("the quotient census requires Python assertions")
    for perm, _, _ in TWISTS:
        field, basis = twisted_edge_basis(perm, ADD, MUL)
        basis = isotropic_last(field, basis)
        assert splitting_rank(field, basis) == 6
        r, s, u = vertex_basis(field, perm)
        left, right, pairs = pair_indices(field, basis, r, s)
        counts = Counter()
        for i, j in pairs:
            x = matrices(field, basis, left[i:i+1], r[:, None])[:, :, 0]
            y = matrices(field, basis, right[j:j+1], s[:, None])[:, :, 0]
            counts[complete(field, basis, u, x, y)] += 1
        profile = tuple(counts[key] for key in PROFILE_ORDER)
        assert set(counts) <= set(PROFILE_ORDER)
        assert (len(left), len(right), profile) == EXPECTED[perm]
        print(f"Twist {perm}: {len(left)} and {len(right)} pure columns, "
              f"{len(pairs)} pairs, completion profile {profile}.", flush=True)
    print("The vertex quotient of the level three-plane scheme has no F25-rational point.")


if __name__ == '__main__':
    verify()
