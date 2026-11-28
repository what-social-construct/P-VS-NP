"""Test every F25-rational unordered quadratic direction using the five S4 twists.

The census uses F25 coordinates on the Frobenius-twisted edge spaces. Geometric
line exclusions reuse the polar sextic unit test in the labeled residue fields.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import lcm

import numpy as np
import sympy as sp
from sympy.polys.agca.extensions import MonogenicFiniteExtension
from sympy.polys.rings import ring

from gct_collision_cubic_field import coefficients_by_last_variable, horner
from gct_collision_direction import relabelings
from gct_collision_f25_companion import evaluation_inverse, interpolate, monomial_values, simplex
from gct_collision_fiber_net import polar_sextic_inverse
from gct_collision_line_divisor import adapted_grams
from gct_collision_quadrics import quotient_forms_at
from gct_collision_slice import kernel_from_edges
from gct_permanent_frobenius import extension_tables, independent_rows
from gct_permanent_plucker import pencil_coefficients


# Low coefficients of the monic defining polynomial. In each case w generates
# the multiplicative group, as verified when building the logarithm table.
MODULI = {
    2: (2, 4),
    4: (2, 4, 4, 0),
    6: (2, 0, 1, 4, 1, 0),
    8: (2, 4, 3, 0, 1, 0, 0, 0),
}
# Class representative, class size, counts of pure points, eligible points,
# and S4 representatives among the eligible points of this twist.
TWISTS = (
    ((0, 1, 2, 3), 1, (964, 828, 36)),
    ((1, 0, 2, 3), 6, (586, 538, 137)),
    ((1, 0, 3, 2), 3, (624, 624, 79)),
    ((0, 2, 3, 1), 8, (658, 642, 214)),
    ((1, 2, 3, 0), 6, (672, 672, 168)),
)
EDGES = tuple(combinations(range(4), 2))
# Additional (D,H) covector pairs used when the standard section does not
# give a unit. Coordinates use the same packed field elements as the census.
SUPPLEMENTARY_FRAMES = {
    2: (
        ((5, 24, 9, 12, 12), (22, 12, 1, 10, 23)),
        ((15, 23, 3, 6, 21), (21, 0, 19, 3, 14)),
        ((23, 9, 16, 7, 23), (7, 2, 13, 15, 16)),
    ),
    4: (((177, 316, 408, 403, 385), (58, 337, 486, 102, 222)),),
}


class Extension:
    """Packed base-five elements; logarithmic products and digitwise sums."""

    def __init__(self, degree, base_add, base_mul):
        self.degree = degree
        self.order = 5**degree
        self.log = np.full(self.order, -1, dtype=np.int32)
        self.exp = np.empty(self.order-1, dtype=np.int32)
        element = 1
        top_place = 5**(degree-1)
        for i in range(self.order-1):
            assert self.log[element] == -1 and element != 0
            self.exp[i] = element
            self.log[element] = i
            top, lower = divmod(element, top_place)
            element = 5*lower
            for j, coefficient in enumerate(MODULI[degree]):
                if coefficient and top:
                    place = 5**j
                    digit = element // place % 5
                    element += place*((digit-top*coefficient) % 5 - digit)
        assert element == 1
        # Split into at most four-digit blocks to avoid an order-squared table.
        width = min(degree, 4)
        self.block_size = 5**width
        block = np.arange(self.block_size, dtype=np.int32)
        self.sum_table = np.zeros((len(block), len(block)), dtype=np.int32)
        for j in range(width):
            digit = block // 5**j % 5
            self.sum_table += (digit[:, None]+digit) % 5 * 5**j

        # Embed the census field F5[u]/(u^2-2); a primitive eighth root
        # has square either 2 or 3, and its cube exchanges those choices.
        u = self.exp[(self.order-1)//8]
        if self.mul(u, u) != 2:
            u = self.power(u, 3)
        assert self.mul(u, u) == 2
        self.embed = np.array([self.add(i % 5, self.mul(i//5, u)) for i in range(25)])
        assert np.array_equal(self.add(self.embed[:, None], self.embed), self.embed[base_add])
        assert np.array_equal(self.mul(self.embed[:, None], self.embed), self.embed[base_mul])
        self.restrict = np.full(self.order, -1, dtype=np.int32)
        self.restrict[self.embed] = np.arange(25)

    def add(self, a, b):
        size = self.block_size
        return self.sum_table[a % size, b % size] + size*self.sum_table[a//size, b//size]

    def mul(self, a, b):
        return np.where((a == 0) | (b == 0), 0,
                        self.exp[(self.log[a]+self.log[b]) % (self.order-1)])

    def power(self, a, n):
        exponents = self.log[a].astype(np.int64)
        return np.where(a == 0, int(n == 0), self.exp[(exponents*n) % (self.order-1)])

    def linear_combination(self, basis, coordinates):
        result = 0
        for row, coefficients in zip(basis, coordinates.T):
            result = self.add(result, self.mul(row[:, None], self.embed[coefficients]))
        return result


def twisted_edge_basis(permutation, base_add, base_mul):
    indices = [EDGES.index(tuple(sorted((permutation[i], permutation[j])))) for i, j in EDGES]
    remaining = set(range(6))
    cycles = []
    while remaining:
        first = min(remaining)
        cycle = [first]
        while indices[cycle[-1]] != first:
            cycle.append(indices[cycle[-1]])
        remaining.difference_update(cycle)
        cycles.append(cycle)
    field = Extension(2*lcm(*(len(cycle) for cycle in cycles)), base_add, base_mul)
    basis = []
    for cycle in cycles:
        # One seed in F_(25^length), in a power basis over F25.
        generator = field.exp[(field.order-1)//(25**len(cycle)-1)]
        for exponent in range(len(cycle)):
            row = np.zeros(6, dtype=np.int32)
            seed = field.power(generator, exponent)
            for edge in cycle:
                row[edge] = seed
                seed = field.power(seed, 25)
            basis.append(row)
    basis = np.array(basis)
    assert np.array_equal(field.power(basis, 25), basis[:, indices])
    prime_basis = np.concatenate((basis, field.mul(field.embed[5], basis)))
    digits = prime_basis[:, :, None] // (5**np.arange(field.degree)) % 5
    assert len(independent_rows(digits.reshape(12, -1))) == 12
    return field, basis


@lru_cache(maxsize=1)
def pure_permanent():
    algebra, *variables = ring("a,b,c,d,e,f", sp.GF(5))
    coefficients = pencil_coefficients(algebra, (kernel_from_edges(variables),))
    return [coefficients[d, 0, 0] for d in (2, 3, 4)]


def pure_values(field, edges):
    powers = [[field.power(edge, i) for i in range(5)] for edge in edges]
    values = []
    for polynomial in pure_permanent():
        value = 0
        for exponents, coefficient in polynomial.items():
            term = int(coefficient) % 5
            for j, exponent in enumerate(exponents):
                if exponent:
                    term = field.mul(term, powers[j][exponent])
            value = field.add(value, term)
        values.append(value)
    return np.array(values)


@lru_cache(maxsize=1)
def interpolation_nodes():
    nodes = simplex(6)
    return nodes, evaluation_inverse(monomial_values(nodes))


def pure_twist_polynomials(field, basis):
    nodes, inverse = interpolation_nodes()
    edges = field.linear_combination(basis, np.array(nodes))
    values = field.restrict[pure_values(field, edges)]
    assert np.all(values >= 0)
    polynomials = []
    for degree, row in enumerate(interpolate(values, inverse), 2):
        polynomial = {m: int(c) for m, c in zip(nodes, row) if c}
        assert all(sum(m) == degree for m in polynomial)
        polynomials.append(polynomial)
    return polynomials


def projective_batches():
    """Disjoint first-nonzero-coordinate charts, using at most 25^4 columns."""
    for pivot in range(6):
        free = 5-pivot
        width = min(free, 4)
        if width:
            tails = np.indices((25,)*width, dtype=np.uint8).reshape(width, -1)
        else:
            tails = np.empty((0, 1), dtype=np.uint8)
        rows = np.zeros((6, tails.shape[1]), dtype=np.uint8)
        rows[pivot] = 1
        rows[6-width:] = tails
        for lead in range(25 if free == 5 else 1):
            if free == 5:
                rows[1] = lead
            yield rows


def census(permutation, base_add, base_mul):
    field, basis = twisted_edge_basis(permutation, base_add, base_mul)
    # Coefficients are already encoded in F25. Horner arithmetic uses the
    # base field tables throughout the exhaustive projective search.
    polynomials = [coefficients_by_last_variable(p, int) for p in pure_twist_polynomials(field, basis)]
    accepted = []
    tested = 0
    for batch in projective_batches():
        tested += batch.shape[1]
        for f in polynomials:
            values = horner(f, batch, base_add, base_mul)
            batch = batch[:, values == 0]
        accepted.append(batch.T)
    assert tested == (25**6-1)//24
    edges = field.linear_combination(basis, np.concatenate(accepted))
    assert not np.any(pure_values(field, edges))

    eligible = np.ones(edges.shape[1], dtype=bool)
    for vertex in range(4):
        a, b, c = [row for row, edge in zip(edges, EDGES) if vertex in edge]
        eligible &= field.add(field.add(a, b), c) != 0
    def normalized(image):
        inverse = field.power(image[0], field.order-2)
        return tuple(map(int, field.mul(np.array(image), inverse)))

    representatives = set()
    for point in edges[:, eligible].T:
        representatives.add(min(normalized(image) for image in relabelings(point) if image[0]))
    counts = (edges.shape[1], int(eligible.sum()), len(representatives))
    return counts, sorted(representatives), field.degree


def exclude_lines(points, degree):
    w = sp.Symbol("w")
    modulus = w**degree + sum(c*w**j for j, c in enumerate(MODULI[degree]))
    field = MonogenicFiniteExtension(sp.Poly(modulus, w, modulus=5))

    @lru_cache(maxsize=None)
    def unpack(element):
        return field(sum((element//5**j % 5)*w**j for j in range(degree)))

    # Each chart gives a unit identity checked in its own section algebra.
    frames = [([unpack(c) for c in d], [unpack(c) for c in h])
              for d, h in SUPPLEMENTARY_FRAMES.get(degree, ())]
    counts = Counter()
    for point in points:
        forms = quotient_forms_at([unpack(x) for x in point], field)
        if polar_sextic_inverse(forms, field) is not None:
            counts[0] += 1
            continue
        for j, (d, h) in enumerate(frames, 1):
            if polar_sextic_inverse(adapted_grams(forms, d, h, field), field) is not None:
                counts[j] += 1
                break
        else:
            raise ArithmeticError(f"no geometric exclusion for {point} in degree {degree}")
    assert sum(counts.values()) == len(points)
    return dict(sorted(counts.items()))


def verify():
    if not __debug__:
        raise RuntimeError("the census requires Python assertions")
    _, _, base_add, base_mul, _ = extension_tables((3, 0))
    base_add, base_mul = base_add.astype(np.uint8), base_mul.astype(np.uint8)
    sums = np.zeros(2, dtype=int)
    for permutation, size, expected in TWISTS:
        counts, points, degree = census(permutation, base_add, base_mul)
        assert counts == expected
        sums += size*np.array(counts[:2])
        frames = exclude_lines(points, degree)
        print(f"{permutation}: {counts[0]} pure, {counts[1]} eligible, "
              f"{counts[2]} vertex orbits excluded; frame counts {frames}.", flush=True)
    # Each rational geometric orbit contributes |S4| pairs (g, fixed point)
    # to the twist sum, even with nontrivial stabilizer on the pure locus.
    assert np.array_equal(sums, 24*np.array([652, 629]))
    print("All 629 eligible F25-rational unordered pure points have empty geometric line fiber.")


if __name__ == "__main__":
    verify()
