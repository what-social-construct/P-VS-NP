"""Check every F25-defined two-plane eligible to lie in a geometric level three-plane."""

from collections import Counter
from functools import lru_cache
from itertools import permutations, product

import numpy as np
import sympy as sp
from sympy.polys.agca.extensions import MonogenicFiniteExtension
from sympy.polys.rings import ring

from gct_collision_f25 import evaluate_batch
from gct_collision_f25_companion import INV, NEG
from gct_marked_quadratic_pairs import (
    ADD, MUL, completion_profile, marked_pairs, pure_columns_from_equations,
)
from gct_permanent_frobenius import field_sum
from gct_permanent_plucker import pencil_coefficients
from gct_permanent_readout_graph import graph_direction


FROB = np.array([a % 5 + 5 * ((-(a // 5)) % 5) for a in range(25)])
AXES = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
CERTIFICATES = ((6, "inconsistent"), (6, "higher"), (5, "inconsistent"),
                (5, "unit"), (4, "unit"), (3, "unit"))


def projective_points():
    return ([(1, a, b) for a, b in product(range(25), repeat=2)]
            + [(0, 1, a) for a in range(25)] + [(0, 0, 1)])


def dot(left, right):
    return int(field_sum(ADD, (MUL[a, b] for a, b in zip(left, right))))


def normalize(triple):
    factor = INV[next(x for x in triple if x)]
    return tuple(int(MUL[factor, x]) for x in triple)


def normal_orbits():
    """Normals in the dual of the trace-zero space are taken modulo constants."""
    remaining = set(projective_points())
    result = []
    while remaining:
        normal = min(remaining)
        orbit = set()
        for p in permutations((*normal, 0)):
            image = normalize([ADD[x, NEG[p[3]]] for x in p[:3]])
            orbit.add(image)
            orbit.add(tuple(map(int, FROB[list(image)])))
        assert orbit <= remaining
        remaining -= orbit
        result.append((normal, len(orbit)))
    assert len(result) == 27 and sum(count for _, count in result) == 651
    return result


def readout_basis(normal):
    points = [p for p in projective_points() if dot(p, normal) == 0]
    assert len(points) == 26
    prime = sorted(p for p in points if max(p) < 5)
    assert len(prime) == (6 if max(normal) < 5 else 1)
    first = prime[0]
    second = next(p for p in sorted(points, key=lambda p: (max(p) >= 5, p)) if p != first)
    third = next(p for p in AXES if dot(p, normal))
    return first, second, third


def encode_coefficient(value):
    """Pack the canonical degree-at-most-one representative modulo theta²-2."""
    code = 0
    for coefficient in value.rep.to_list():
        code = 5 * code + int(coefficient) % 5
    return code


@lru_cache(maxsize=1)
def coefficient_field():
    theta = sp.Symbol("theta")
    field = MonogenicFiniteExtension(sp.Poly(theta**2 - 2, theta, modulus=5))
    elements = [field(i % 5) + field(i // 5) * field.generator for i in range(25)]
    assert [encode_coefficient(v) for v in elements] == list(range(25))
    for i, a in enumerate(elements):
        for j, b in enumerate(elements):
            assert encode_coefficient(a + b) == ADD[i, j]
            assert encode_coefficient(a * b) == MUL[i, j]
    return field, elements


@lru_cache(maxsize=None)
def columns(readout):
    field, elements = coefficient_field()
    algebra, *edges = ring("x0,x1,x2,x3,x4,x5", field)
    z = tuple(algebra.ground_new(elements[i]) for i in readout)
    forms = pencil_coefficients(algebra, [graph_direction(algebra, edges, z)])
    return pure_columns_from_equations(*(forms[d, 0, 0] for d in (2, 3, 4)),
                                       encode=encode_coefficient)


@lru_cache(maxsize=1)
def pure_forms():
    algebra, *variables = ring("x0,x1,x2,x3,x4,x5,z0,z1,z2", sp.GF(5))
    forms = pencil_coefficients(algebra, [graph_direction(algebra, variables[:6], variables[6:])])
    return [(forms[d, 0, 0], [forms[d, 0, 0].diff(v) for v in variables]) for d in (2, 3, 4)]


@lru_cache(maxsize=None)
def gradients(readout):
    left = columns(readout)
    arguments = np.vstack((left.T, np.repeat(np.array(readout)[:, None], len(left), axis=1)))
    result = []
    for form, derivatives in pure_forms():
        assert not np.any(evaluate_batch(form, arguments, ADD, MUL))
        result.append(np.column_stack([evaluate_batch(d, arguments, ADD, MUL)
                                       for d in derivatives]))
    return result


def enumerate_pairs(normal):
    readouts = readout_basis(normal)
    first, second = readouts[:2]
    # The directional derivative is linear in the six unknown second edges.
    # The three prescribed second readout coordinates give its constant term.
    polars = []
    for gradient in gradients(first):
        constant = field_sum(ADD, (MUL[gradient[:, 6+i], second[i]] for i in range(3)))
        polars.append(np.column_stack((gradient[:, :6], constant)))
    pairs = marked_pairs(columns(first), columns(second), readouts, polars=polars)
    assert len({tuple(np.concatenate(pair)) for pair in pairs}) == len(pairs)
    return readouts, pairs


def rational_line_count(normal, left, right):
    if max(normal) >= 5:
        # The first readout is the unique prime-field projective point of H.
        return int(np.all(left < 5))
    return int(np.all(right < 5)) + sum(
        int(np.all(ADD[left, MUL[s, right]] < 5)) for s in range(5)
    )


def verify():
    if not __debug__:
        raise RuntimeError("the certificate requires Python assertions")
    totals, lines, prime = Counter(), Counter(), Counter()
    print("Normal | orbit size | pairs | rank/certificate counts in order", CERTIFICATES, flush=True)
    for normal, size in normal_orbits():
        readouts, pairs = enumerate_pairs(normal)
        counts = Counter()
        for left, right in pairs:
            certificate = completion_profile(left, right, readouts)
            assert certificate in CERTIFICATES, (normal, left, right, certificate)
            counts[certificate] += 1
            lines[rational_line_count(normal, left, right)] += size
        for certificate, count in counts.items():
            totals[certificate] += size * count
            if max(normal) < 5:
                prime[certificate] += size * count
        print(normal, size, len(pairs), tuple(counts[key] for key in CERTIFICATES), flush=True)
    assert tuple(totals[key] for key in CERTIFICATES) == (1896, 1772, 100, 208, 48, 12)
    assert tuple(prime[key] for key in CERTIFICATES) == (240, 284, 28, 64, 0, 0)
    assert lines == {0: 3172, 1: 708, 6: 156}
    assert sum(totals.values()) == sum(lines.values()) == 4036
    print("All 4036 marked two-planes with rank-two readout have empty geometric completion fibers.")


if __name__ == "__main__":
    verify()
