"""Compute local lengths in the original twelve marked-pair equations at five."""

from functools import lru_cache
from itertools import product

import numpy as np
import sympy as sp
from sympy.polys.agca.extensions import MonogenicFiniteExtension
from sympy.polys.matrices import DomainMatrix

from gct_collision_f25_companion import PENCIL_INVERSE, PENCIL_NODES, PENCIL_POWERS
from gct_marked_quadratic_pairs import MARKED, PERMUTATIONS, matrices
from gct_marked_rational_subline import exceptional_residue_points


class ResidueArithmetic:
    """Represent a batch of field elements by its last axis of power-basis coefficients."""

    def __init__(self, field):
        self.field = field
        self.degree = field.rank
        self.modulus = np.array([int(c) % 5 for c in reversed(field.modulus.all_coeffs())])
        self.basis = [field.generator**i for i in range(self.degree)]

    def digits(self, value):
        result = np.zeros(self.degree, dtype=int)
        coeffs = value.rep.to_list()
        result[:len(coeffs)] = [int(c) % 5 for c in reversed(coeffs)]
        return result

    def element(self, digits):
        return sum((int(c) * b for c, b in zip(digits, self.basis) if c), self.field.zero)

    def multiply(self, left, right):
        left, right = np.broadcast_arrays(left, right)
        product_coeffs = np.zeros((*left.shape[:-1], 2*self.degree-1), dtype=int)
        for i in range(self.degree):
            product_coeffs[..., i:i+self.degree] += left[..., i:i+1] * right
        for i in range(2*self.degree-2, self.degree-1, -1):
            product_coeffs[..., i-self.degree:i] -= (product_coeffs[..., i:i+1] % 5) * self.modulus[:-1]
        return product_coeffs[..., :self.degree] % 5


@lru_cache(None)
def pencil_weights():
    """Prime-field linear maps from (constant, 12 edges) to the four permanent factors."""
    permutations = np.asarray(PERMUTATIONS)
    s, t = PENCIL_NODES.T
    columns = []
    for index in range(13):
        unit = np.eye(13, dtype=int)[index]
        r, q = MARKED[:2] if index == 0 else ((0, 0, 0),) * 2
        a = matrices(unit[None, 1:7], r)[0]
        b = matrices(unit[None, 7:], q)[0]
        grid = (unit[0] + s[:, None, None]*a + t[:, None, None]*b) % 5
        columns.append([grid[:, i, permutations[:, i]].T for i in range(4)])
    return np.moveaxis(np.asarray(columns), 0, -1)


@lru_cache(None)
def splits(power):
    return [(a, tuple(i-j for i, j in zip(power, a)))
            for a in product(*(range(n+1) for n in power))]


class PencilExpansion:
    """Coefficients of the binary permanent along a formal change of the twelve edges."""

    def __init__(self, arithmetic, point, variables):
        self.arithmetic = arithmetic
        self.entries = {}
        self.first_pair = {}
        self.second_pair = {}
        self.indices = [i for i, power in enumerate(PENCIL_POWERS) if sum(power) >= 2]
        assert not np.any(self.evaluate((0,)*variables, point))

    def evaluate(self, power, edges):
        vector = np.zeros((13, self.arithmetic.degree), dtype=int)
        vector[0, 0] = int(not any(power))
        vector[1:] = edges
        self.entries[power] = (pencil_weights() @ vector) % 5
        multiply = self.arithmetic.multiply
        cuts = splits(power)
        for (i, j), pairs in (((0, 1), self.first_pair), ((2, 3), self.second_pair)):
            pairs[power] = sum(multiply(self.entries[a][i], self.entries[b][j]) for a, b in cuts) % 5
        products = sum(multiply(self.first_pair[a], self.second_pair[b]) for a, b in cuts)
        node_values = products.sum(axis=0) % 5
        return (PENCIL_INVERSE[self.indices] @ node_values) % 5


def jacobian(arithmetic, point):
    expansion = PencilExpansion(arithmetic, point, 1)
    columns = []
    for j in range(12):
        delta = np.zeros_like(point)
        delta[j, 0] = 1
        columns.append(expansion.evaluate((1,), delta))
    entries = np.stack(columns, axis=1)
    rows = [[arithmetic.element(a) for a in row] for row in entries]
    return DomainMatrix.from_list(rows, arithmetic.field)


def truncated_length(residual, monomials, field):
    """Compute the quotient dimension modulo all terms of order greater than the cutoff."""
    relations = []
    for a in monomials:
        for coefficients in residual:
            row = [coefficients.get(tuple(i-j for i, j in zip(b, a)), field.zero)
                   for b in monomials]
            if any(row):
                relations.append(row)
    if not relations:
        return len(monomials)
    matrix = DomainMatrix.from_list(relations, field)
    return len(monomials) - len(matrix.rref(method="GJ")[1])


def local_hilbert_function(field, coordinates, max_degree=6):
    """Implicitly eliminate the Jacobian pivots and return the positive Hilbert layers."""
    arithmetic = ResidueArithmetic(field)
    point = np.asarray([arithmetic.digits(c) for c in coordinates])
    jac = jacobian(arithmetic, point)
    cols = jac.rref(method="GJ")[1]
    rows = jac.extract(range(12), cols).transpose().rref(method="GJ")[1]
    block = jac.extract(rows, cols)
    inverse = block.inv().to_list()
    free = [j for j in range(12) if j not in cols]
    unused = [i for i in range(12) if i not in rows]
    n = len(free)
    assert 1 <= n <= 2
    expansion = PencilExpansion(arithmetic, point, n)
    monomials = [(0,)*n]
    residual = [{} for _ in unused]
    layers = [1]
    for degree in range(1, max_degree+1):
        for alpha in product(range(degree+1), repeat=n):
            if sum(alpha) != degree:
                continue
            edges = np.zeros_like(point)
            if degree == 1:
                edges[free[alpha.index(1)], 0] = 1
            raw = expansion.evaluate(alpha, edges)
            rhs = [arithmetic.element(raw[i]) for i in rows]
            for index, row in zip(cols, inverse):
                correction = -sum((a*b for a, b in zip(row, rhs)), field.zero)
                edges[index] = arithmetic.digits(correction)
            values = expansion.evaluate(alpha, edges)
            assert not np.any(values[list(rows)])
            for equation, i in zip(residual, unused):
                equation[alpha] = arithmetic.element(values[i])
            monomials.append(alpha)
        length = truncated_length(residual, monomials, field)
        increment = length - sum(layers)
        if increment == 0:
            return tuple(layers)
        assert increment > 0
        layers.append(increment)
    raise ValueError(f"local length did not stabilize through degree {max_degree}")


def verify():
    if not __debug__:
        raise RuntimeError("the coefficient checks require assertions")
    t = sp.Symbol("t")
    quadratic = MonogenicFiniteExtension(sp.Poly(t**2-2, t, modulus=5))
    # The prime-field solution and one member of the last quadratic orbit in
    # the seven-point census use the established a+5b code for a+b*sqrt(2).
    small = (
        ((0, 2, 0, 0, 0, 3, 4, 1, 3, 4, 4, 0), (1, 1, 1, 1)),
        ((12, 20, 15, 5, 13, 20, 8, 16, 11, 21, 2, 21), (1, 1)),
    )
    for codes, expected in small:
        point = [quadratic(int(c % 5)) + (c // 5)*quadratic.generator for c in codes]
        layers = local_hilbert_function(quadratic, point)
        assert layers == expected
        print("Separating edge", codes[6], "local Hilbert function", layers, flush=True)
    degrees = []
    for field, point in exceptional_residue_points():
        layers = local_hilbert_function(field, point)
        assert layers == (1, 2, 3, 3, 2, 1)
        degrees.append(field.rank)
        print("Residue degree", field.rank, "local Hilbert function", layers, flush=True)
    assert sorted(degrees) == [2, 2, 3, 3, 3, 3, 6, 6, 10, 10]
    length = 4 + 2*2 + 12*sum(degrees)
    assert length == 584
    print("The twelve isolated closed points account for length 584 over F5.")


if __name__ == "__main__":
    verify()
