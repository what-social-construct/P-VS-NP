"""Five affine coordinates for the pure vertex quotient in characteristic five.

With M variable the five relations present the homogeneous pure invariant
algebra. On M nonzero, the projective quotient is the M=1 slice modulo
fourth-root scaling over the algebraic closure.
"""

from itertools import combinations, product

import numpy as np
import sympy as sp
from sympy.polys.groebnertools import groebner
from sympy.polys.orderings import MonomialOrder
from sympy.polys.rings import ring

from gct_collision_direction import relabelings
from gct_collision_f25 import evaluate_batch
from gct_collision_slice import kernel_from_edges
from gct_permanent_frobenius import extension_tables
from gct_permanent_plucker import pencil_coefficients


WEIGHTS = (1, 2, 3, 3, 5)


def elementary2(values):
    return sum(x*y for x, y in combinations(values, 2))


def chow_coordinates(edges):
    """Return the coefficients of prod(T+u_i U+z_i V), then the signed product."""
    u = [3*(x+y) for x, y in zip(edges[:3], reversed(edges[3:]))]
    d = [3*(x-y) for x, y in zip(edges[:3], reversed(edges[3:]))]
    z = [v*v for v in d]
    a, b, c = sum(u), elementary2(u), u[0]*u[1]*u[2]
    l, p, r = sum(z), elementary2(z), z[0]*z[1]*z[2]
    m = a*l - sum(t*s for t, s in zip(u, z))
    n = sum(z[i]*u[(i+1) % 3]*u[(i+2) % 3] for i in range(3))
    o = sum(u[i]*z[(i+1) % 3]*z[(i+2) % 3] for i in range(3))
    return a, b, c, l, m, n, p, o, r, d[0]*d[1]*d[2]


def pure_coefficients(chow):
    a, b, c, l, m, n, p, _, _, w = chow
    return (
        3*a**2 + 2*b + 2*l,
        2*a*b + 3*c + 4*a*l + 3*m + w,
        4*a**4 + 2*a**2*b + 4*b**2 + 2*a*c + 4*a**2*l + 4*b*l + 2*n + 4*p + 3*a*w,
    )


def vertex_product(chow):
    a, _, _, l, _, _, p, _, _, w = chow
    return a**4 + 3*a*a*l + p + l*l + 3*a*w


def direction_coordinates(edges):
    """Return the five homogeneous quotient coordinates and the vertex-sum product."""
    chow = chow_coordinates(edges)
    a, b, c, _, m, _, _, o, _, _ = chow
    return (a, b, c, m, o), vertex_product(chow)


def restore_chow(coordinates, vertex_sum_product):
    """Recover the five eliminated coefficients in the pure M-slice."""
    a, b, c, m, o = coordinates
    l = a*a - b
    w = -(2*a*b + 3*c + 4*a*l + 3*m)
    p = vertex_sum_product - a**4 - 3*a*a*l - l*l - 3*a*w
    n = -3*(4*a**4 + 2*a*a*b + 4*b*b + 2*a*c + 4*a*a*l + 4*b*l + 4*p + 3*a*w)
    return a, b, c, l, m, n, p, o, w*w, w


def chow_relations(chow):
    """The binary quadratic and cubic obtained by centering the two triples."""
    a, b, c, l, m, n, p, o, r, _ = chow
    A, B, C = a*a-3*b, 2*a*l-3*m, l*l-3*p
    D = 2*a**3-9*a*b+27*c
    E = 2*a*a*l-3*(a*m+b*l)+9*n
    F = 2*a*l*l-3*(l*m+a*p)+9*o
    G = 2*l**3-9*l*p+27*r
    delta = B*B-4*A*C
    return (C*D-B*E+A*F, C*E-B*F+A*G, D*F-E*E-A*delta,
            D*G-E*F-B*delta, E*G-F*F-C*delta)


def pure_quotient_equations(coordinates, vertex_sum_product):
    return chow_relations(restore_chow(coordinates, vertex_sum_product))


class SecondaryWeightOrder(MonomialOrder):
    """Compare the weight in m,o,M, then break ties lexicographically."""

    def __call__(self, powers):
        m, o, h, a, b, c = powers
        return 3*m+5*o+4*h, m, o, h, a, b, c


def pure_module_presentation():
    """Give the pure invariant algebra over F5[a,b,c], with M still a variable."""
    algebra, m, o, h, a, b, c = ring("m,o,h,a,b,c", sp.GF(5), SecondaryWeightOrder())
    equations = pure_quotient_equations((a,b,c,m,o), h)
    rules = groebner(list(equations), algebra)
    assert all(f.LC == algebra.domain.one for f in rules)
    leading = {f.LM for f in rules}
    assert leading == {f.LM for f in (m**3, m*o, m*h, o**2, h**2)}
    basis = (algebra.one, m, h, o, m**2, h*o)
    return algebra, rules, basis


def pure_module_products():
    """Return the symmetric table (i,j) -> six coefficients in F5[a,b,c]."""
    algebra, rules, basis = pure_module_presentation()
    primary, *_ = ring("a,b,c", sp.GF(5))
    positions = {f.LM[:3]: i for i, f in enumerate(basis)}
    table = {}
    weights = (0, 3, 4, 5, 6, 9)
    for i, x in enumerate(basis):
        for j in range(i, len(basis)):
            reduced = (x*basis[j]).rem(rules)
            terms = [{} for _ in basis]
            for powers, coefficient in reduced.items():
                k = positions[powers[:3]]
                a, b, c = powers[3:]
                assert a+2*b+3*c+weights[k] == weights[i]+weights[j]
                terms[k][powers[3:]] = coefficient
            coefficients = tuple(primary.from_dict(part) for part in terms)
            # Check the separated coefficients back in the original polynomial ring.
            lifted = [algebra.from_dict({(0,0,0)+e: v for e,v in p.items()})
                      for p in coefficients]
            assert sum(z*v for z,v in zip(basis, lifted)) == reduced
            table[i,j] = table[j,i] = coefficients
    return table


def verify_pure_hilbert_series():
    """Count invariant monomials by edge-cycle type before the regular sequence."""
    t = sp.Symbol("t")
    cycle_index = (1/(1-t)**6 + 9/((1-t)**2*(1-t**2)**2) +
                   8/(1-t**3)**2 + 6/((1-t**2)*(1-t**4)))/24
    numerator = cycle_index * sp.prod(1-t**d for d in (2,3,4,1,2,3))
    assert sp.cancel(numerator) == 1+t**3+t**4+t**5+t**6+t**9
    fiber, m, o, h = ring("m,o,h", sp.GF(5), "lex")
    zero = fiber.zero
    specialized = pure_quotient_equations((zero, zero, zero, m, o), h)
    # Compare coefficients directly. With python-flint 0.6, equal SymPy
    # ring polynomials can have different hashes after Gröbner reduction.
    expected = [m**3+h*o, m*o, m*h, o**2, h**2]
    basis = groebner(list(specialized), fiber)
    assert sorted(basis, key=lambda f: f.LM) == sorted(expected, key=lambda f: f.LM)
    assert len(pure_module_products()) == 36


def verify_polynomial_identities():
    algebra, *edges = ring("x01,x02,x03,x12,x13,x23", sp.GF(5))
    chow = chow_coordinates(edges)
    q = pencil_coefficients(algebra, (kernel_from_edges(edges),))
    assert pure_coefficients(chow) == tuple(q[i, 0, 0] for i in (2, 3, 4))
    sums = [sum(edges[i] for i in incident) for incident in
            ((0, 1, 2), (0, 3, 4), (1, 3, 5), (2, 4, 5))]
    assert vertex_product(chow) == sp.prod(sums)
    assert not any(chow_relations(chow)) and chow[-1]**2 == chow[-2]
    for permuted in relabelings(edges):
        assert chow_coordinates(permuted) == chow
    quotient, a, b, c, m, o, h = ring("a,b,c,m,o,h", sp.GF(5))
    restored = restore_chow((a,b,c,m,o), h)
    assert pure_coefficients(restored) == (quotient.zero,)*3 and vertex_product(restored) == h
    # An order-two scalar would leave only the even coordinate b. The last
    # relation forces b=0 there, and the third then forces h=0.
    zero = quotient.zero
    assert pure_quotient_equations((zero,b,zero,zero,zero), h)[-1] == 2*b**5
    assert pure_quotient_equations((zero,)*5, h)[2] == h**2


def verify_affine_fibers():
    """Compare complete affine Chow fibers with independent S4 orbits over F5."""
    fibers = {}
    for edges in product(range(5), repeat=6):
        key = tuple(v % 5 for v in chow_coordinates(edges))
        fibers.setdefault(key, set()).add(edges)
    for fiber in fibers.values():
        assert fiber == set(relabelings(next(iter(fiber))))
    return len(fibers)


def prime_field_quotient():
    """Enumerate the F5 twists of fourth-root scaling on the M=1 slice."""
    counts = []
    for h in range(1, 5):
        points = set()
        for coordinates in product(range(5), repeat=5):
            if any(x % 5 for x in pure_quotient_equations(coordinates, h)):
                continue
            orbit = frozenset(tuple(t**w*v % 5 for w, v in zip(WEIGHTS, coordinates))
                              for t in range(1, 5))
            # Trivial fourth-root stabilizer on all points in this census.
            assert len(orbit) == 4
            points.add(orbit)
        counts.append(len(points))
    assert counts == [7, 11, 2, 7]
    return counts


def quadratic_field_quotient():
    """Count pure quotient points independently over F25 using its invariant equations."""
    _, _, add, multiply, _ = extension_tables((3, 0))
    add, multiply = add.astype(np.uint8), multiply.astype(np.uint8)
    elements = np.arange(25, dtype=np.uint8)
    inverse = np.argmax(multiply == 1, axis=1)
    negative = np.argmax(add == 0, axis=1)
    squares = multiply[elements, elements]
    fourth = np.unique(multiply[squares[1:], squares[1:]])
    assert len(fourth) == 6
    twists = sorted({min(multiply[t, fourth]) for t in elements[1:]})
    assert len(twists) == 4
    algebra, *generators = ring("a,b,c,m,o,h", sp.GF(5))
    *coords, h = generators
    equations = pure_quotient_equations(coords, h)
    last = coords[-1]
    leading = equations[0].coeff_wrt(last, 1)
    constant = equations[0].coeff_wrt(last, 0)
    assert leading*last + constant == equations[0]
    grid = np.indices((25,)*4, dtype=np.uint8).reshape(4, -1)
    counts = []
    for twist in twists:
        base = np.vstack((grid, np.zeros(grid.shape[1], dtype=np.uint8),
                          np.full(grid.shape[1], twist, dtype=np.uint8)))
        slopes = evaluate_batch(leading, base, add, multiply)
        constants = evaluate_batch(constant, base, add, multiply)
        regular = slopes != 0
        rows = base[:, regular]
        rows[4] = multiply[negative[constants[regular]], inverse[slopes[regular]]]
        # When slope and constant vanish, all 25 last-coordinate values work.
        exceptional = base[:, ~regular & (constants == 0)]
        expanded = np.repeat(exceptional, 25, axis=1)
        expanded[4] = np.tile(elements, exceptional.shape[1])
        rows = np.column_stack((rows, expanded))
        for equation in equations[1:]:
            rows = rows[:, evaluate_batch(equation, rows, add, multiply) == 0]
        assert np.all(evaluate_batch(equations[0], rows, add, multiply) == 0)
        # The globally free fourth-root action has four rational scalars.
        assert rows.shape[1] % 4 == 0
        counts.append(rows.shape[1]//4)
    assert sum(counts) == 629
    return list(zip(map(int, twists), counts))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("the coordinate checks require Python assertions")
    verify_polynomial_identities()
    verify_pure_hilbert_series()
    print("Pure invariant algebra over F5[a,b,c]: six standard monomials and 21 product reductions.")
    print(f"All unrestricted polynomial identities hold; {verify_affine_fibers()} affine F5 orbit fibers.")
    counts = prime_field_quotient()
    print(f"Pure projective quotient over F5, M nonzero: {counts} by twist, {sum(counts)} points.")
    census = quadratic_field_quotient()
    print(f"Pure projective quotient over F25, M nonzero: {census} by twist, 629 points.")
