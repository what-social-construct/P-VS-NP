"""Exclude geometric quadratic common lines at every F125-rational kernel direction."""

from collections import Counter

import numpy as np
import sympy as sp
from sympy.polys.agca.extensions import MonogenicFiniteExtension

from gct_collision_direction import rational_level_lines, relabelings
from gct_collision_f25 import evaluate_batch
from gct_collision_fiber_net import polar_sextic_inverse
from gct_collision_kernel_reduction import first_variations
from gct_collision_line_divisor import adapted_grams
from gct_collision_quadrics import quotient_forms_at
from gct_permanent_frobenius import extension_tables


def coefficients_by_last_variable(polynomial, encode=lambda value: int(value) % 5):
    """Group a sparse polynomial by its last variable for recursive Horner evaluation."""
    if not polynomial:
        return 0
    if () in polynomial:
        return encode(polynomial[()])
    coefficients = [{} for _ in range(1 + max(m[-1] for m in polynomial))]
    for m, coefficient in polynomial.items():
        coefficients[m[-1]][m[:-1]] = coefficient
    return tuple(coefficients_by_last_variable(c, encode) for c in coefficients)


def horner(polynomial, coordinates, add, multiply):
    if isinstance(polynomial, int):
        return polynomial
    high, *lower = reversed(polynomial)
    value = horner(high, coordinates[:-1], add, multiply)
    for coefficient in lower:
        term = horner(coefficient, coordinates[:-1], add, multiply)
        value = add[term, multiply[coordinates[-1], value]]
    return value


def pure_chart(add, multiply, frobenius):
    """Solve q2 exactly for the last edge in the chart e01=1 and test q3,q4."""
    pure, _ = first_variations()
    q2, q3, q4 = pure
    assert q2.degrees()[-1] == 1
    constant, linear = coefficients_by_last_variable(q2)
    cubic = coefficients_by_last_variable(q3)
    inverse = np.argmax(multiply == 1, axis=1)
    negative = np.argmax(add == 0, axis=1)
    field = np.arange(125, dtype=np.uint8)
    x1, x2, x3 = np.ix_(field, field, field)
    chart = set()
    for x0 in range(125):
        if x0 != min(x0, frobenius[x0], frobenius[frobenius[x0]]):
            continue
        four = (x0, x1, x2, x3)
        a = horner(linear, four, add, multiply)
        b = horner(constant, four, add, multiply)
        x4 = multiply[inverse[a], negative[b]]
        regular = (a != 0) & (horner(cubic, (*four, x4), add, multiply) == 0)
        indices = np.nonzero(regular)
        rows = np.array([np.full(len(indices[0]), x0), *indices, x4[indices]], dtype=np.uint8)

        # Both coefficients vanish: keep every last edge and test the cubic explicitly.
        exceptional = np.nonzero((a == 0) & (b == 0))
        n = len(exceptional[0])
        if n:
            expanded = np.array([np.full(125*n, x0), *(np.repeat(col, 125) for col in exceptional),
                                 np.tile(field, n)], dtype=np.uint8)
            rows = np.column_stack((rows, expanded[:, evaluate_batch(q3, expanded, add, multiply) == 0]))
        rows = rows[:, evaluate_batch(q4, rows, add, multiply) == 0]
        assert np.all(evaluate_batch(q2, rows, add, multiply) == 0)
        for _ in range(3):
            chart.update((1, *map(int, row)) for row in rows.T)
            rows = frobenius[rows]
    return chart


def projective_orbits(chart, multiply, frobenius):
    inverse = np.argmax(multiply == 1, axis=1)
    remaining = chart.copy()
    orbits = []
    while remaining:
        orbit = set()
        for edges in relabelings(next(iter(remaining))):
            first = next(x for x in edges if x)
            point = multiply[inverse[first], list(edges)]
            for _ in range(3):
                orbit.add(tuple(map(int, point)))
                point = frobenius[point]
        in_chart = {point for point in orbit if point[0] == 1}
        assert in_chart <= remaining
        remaining -= in_chart
        orbits.append(orbit)
    return orbits


def all_vertex_sums_nonzero(point, add):
    triples = ((0, 1, 2), (0, 3, 4), (1, 3, 5), (2, 4, 5))
    return all(add[point[i], add[point[j], point[k]]] for i, j, k in triples)


def sextic_unit_frame(edges, field, elements):
    """Return the first frame with a verified inverse of the polar sextic."""
    forms = quotient_forms_at([elements[i] for i in edges], field)
    if polar_sextic_inverse(forms, field) is not None:
        return 0
    # A common line would make the test fail in every frame. Each success is
    # certified in the length-eight affine section with its boundary excluded.
    d = [elements[i] for i in (115, 31, 28, 106, 103)]
    h = [elements[i] for i in (76, 38, 72, 94, 23)]
    if polar_sextic_inverse(adapted_grams(forms, d, h, field), field) is not None:
        return 1
    raise ArithmeticError(f"no unit certificate for {edges}")


def verify():
    if not __debug__:
        raise RuntimeError("run this arithmetic verifier with Python assertions enabled")
    _, _, add, multiply, frobenius = extension_tables((1, 1, 0))
    add, multiply = add.astype(np.uint8), multiply.astype(np.uint8)
    chart = pure_chart(add, multiply, frobenius)
    orbits = projective_orbits(chart, multiply, frobenius)
    lines = set().union(*orbits)
    assert {v for v in lines if max(v) < 5} == rational_level_lines()
    assert len(chart) == 15356 and len(lines) == 15552
    assert Counter(map(len, orbits)) == {24: 9, 72: 213}
    torus = [o for o in orbits if all_vertex_sums_nonzero(next(iter(o)), add)]
    assert set().union(*torus) == {v for v in lines if all_vertex_sums_nonzero(v, add)}
    assert sum(map(len, torus)) == 14952 and len(torus) == 213
    print(f"{len(lines)} pure projective directions in {len(orbits)} orbits; "
          f"{len(torus)} orbits with all vertex sums nonzero.", flush=True)

    w = sp.Symbol("w")
    field = MonogenicFiniteExtension(sp.Poly(w**3+w+1, w, modulus=5))
    elements = [field(n % 5) + ((n//5) % 5)*field.generator + (n//25)*field.generator**2
                for n in range(125)]
    frames = Counter()
    for orbit in torus:
        representative = min(p for p in orbit if p[0] == 1)
        frames[sextic_unit_frame(representative, field, elements)] += 1
    assert frames == {0: 208, 1: 5}
    print(f"Verified a polar sextic unit on all {sum(frames.values())} torus orbits; "
          f"frame counts {sorted(frames.items())}.")


if __name__ == "__main__":
    verify()
