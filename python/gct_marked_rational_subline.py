"""Factor the marked-pair locus on H having a prime-field projective direction."""

from collections import Counter
from functools import lru_cache, partial

import numpy as np
import sympy as sp
from sympy.polys.agca.extensions import MonogenicFiniteExtension
from sympy.polys.matrices import DomainMatrix

from gct_collision_f25_companion import affine_companion_certificate
from gct_permanent_marked_readout import companion_equations, graph_matrices, pure_directions
from gct_permanent_plucker import OFF_DIAGONAL
from gct_permanent_readout_graph import MARKED, chart


BASE_PAIR = ((0, 2, 0, 0, 0, 3), (4, 1, 3, 4, 4, 0))
RICH_FIRST = {(0, 3, 0, 0, 0, 2), (3, 0, 0, 0, 2, 0)}
VERTEX_SWAP = (3, 1, 2, 0)
EDGE_SWAP = tuple(OFF_DIAGONAL.index(tuple(sorted((VERTEX_SWAP[a], VERTEX_SWAP[b]))))
                  for a, b in OFF_DIAGONAL)
# Per readout line: polar contradictions, degree-four identities, unit bases,
# one-point fibers and fibers of length 24.
EXPECTED = ((0, 150, 7, 1, 2), (2, 140, 7, 1, 0), (0, 58, 10, 1, 0),
            (0, 112, 10, 1, 0), (0, 58, 10, 1, 0), (0, 112, 10, 1, 0))


def frame_at_slope(slope):
    a, b = MARKED[:2]
    first, second = BASE_PAIR
    if slope == 5:
        r, q = b, a
        first, second = second, first
    else:
        r = tuple((x + slope*y) % 5 for x, y in zip(a, b))
        q = b
        first = tuple((x + slope*y) % 5 for x, y in zip(first, second))
    return (*r, -sum(r) % 5), (*q, -sum(q) % 5), first, second


def companion_basis(marked, readout):
    equations, edges = companion_equations(marked, readout)
    basis = sp.groebner([f.as_expr() for f in equations], *edges[0].ring.symbols,
                        modulus=5, order="grevlex")
    return basis, edges


def residue_points(lex, edges):
    """Decompose a length-24 companion fiber into fields and recover its six edges."""
    variables = lex.gens
    assert tuple(p.LM(order="lex").exponents for p in lex.polys) == (
        (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 2, 0), (0, 0, 1, 1), (0, 0, 0, 23))
    factors = sp.Poly(lex[-1], variables[-1], modulus=5).factor_list()[1]
    assert sorted((f.degree(), multiplicity) for f, multiplicity in factors) == [
        (1, 1), (3, 1), (3, 1), (6, 1), (10, 1)]
    for f, _ in factors:
        branch = sp.groebner([*lex, f.as_expr()], *variables, modulus=5, order="lex")
        primitive = variables[-2] if f.degree() == 1 else variables[-1]
        defining, = [p for p in branch.polys if p.as_expr().free_symbols == {primitive}]
        modulus = sp.Poly(defining.as_expr(), primitive, modulus=5)
        assert modulus.is_irreducible
        assert modulus.degree() == (2 if f.degree() == 1 else f.degree())
        # The other three leading monomials are the three remaining variables.
        expected = {tuple((modulus.degree() if v == primitive else 1) * int(i == j)
                          for i in range(len(variables))) for j, v in enumerate(variables)}
        assert {p.LM(order="lex").exponents for p in branch.polys} == expected
        field = MonogenicFiniteExtension(modulus)
        coordinates = []
        for edge in edges:
            normal_form = branch.reduce(edge.as_expr())[1]
            assert normal_form.free_symbols <= {primitive}
            value = field.zero
            for c in sp.Poly(normal_form, primitive, modulus=5).all_coeffs():
                value = value * field.generator + field(int(c))
            coordinates.append(value)
        yield field, coordinates


def exceptional_residue_points():
    """Yield (SymPy field, twelve coordinates) for the ten closed points in the two large fibers."""
    r, q, _, _ = frame_at_slope(0)
    for first in sorted(RICH_FIRST):
        marked = graph_matrices(np.asarray([first]), r)[0]
        basis, edges = companion_basis(marked, q)
        for field, second in residue_points(basis.fglm("lex"), edges):
            yield field, [field(x) for x in first] + second


def invariant_under_readout_swap(first, second):
    """The swap (03) sends the prescribed readout frame (u,v) to (-u,v+2u)."""
    for i, j in enumerate(EDGE_SWAP):
        if first[j] != -first[i] or second[j] != second[i] + 2*first[i]:
            return False
    return True


@lru_cache(maxsize=1)
def pair_jacobian():
    _, equations = chart("pair")
    variables = equations[0].ring.gens
    return equations, [[f.diff(v) for v in variables] for f in equations]


def jacobian_ranks(field, coordinates):
    """Return tangent-equation ranks in P and its fixed scheme at the given point."""
    equations, jacobian = pair_jacobian()

    @lru_cache(maxsize=None)
    def monomial(powers):
        value = field.one
        for x, e in zip(coordinates, powers):
            if e:
                value *= x**e
        return value

    def evaluate(poly):
        return sum((field(int(c)) * monomial(p) for p, c in poly.items()), field.zero)

    assert not any(evaluate(f) for f in equations)
    entries = [[evaluate(f) for f in row] for row in jacobian]
    matrix = DomainMatrix.from_list(entries, field)
    fixed_rows = []
    for i, j in enumerate(EDGE_SWAP):
        first, second = [0]*12, [0]*12
        first[i] += 1
        first[j] += 1
        second[j+6] += 1
        second[i+6] -= 1
        second[i] -= 2
        fixed_rows.extend((first, second))
    augmented = matrix.vstack(DomainMatrix.from_list(fixed_rows, field))
    return len(matrix.rref(method="GJ")[1]), len(augmented.rref(method="GJ")[1])


def verify():
    if not __debug__:
        raise RuntimeError("the fiber checks require Python assertions")
    prime = sp.GF(5)
    first, second = (list(map(prime, e)) for e in BASE_PAIR)
    assert invariant_under_readout_swap(first, second)
    assert jacobian_ranks(prime, first + second) == (11, 12)
    for slope, expected in enumerate(EXPECTED):
        r, q, rational_first, rational_second = frame_at_slope(slope)
        counts = Counter()
        for first, marked in pure_directions(r):
            first = tuple(map(int, first))
            certificate = affine_companion_certificate(marked, partial(graph_matrices, readout=q))
            if certificate:
                counts[certificate.kind] += 1
                continue
            basis, edges = companion_basis(marked, q)
            if list(basis) == [1]:
                counts["unit"] += 1
                continue
            assert basis.is_zero_dimensional
            lex = basis.fglm("lex")
            if first == rational_first:
                assert len(lex) == len(lex.gens) and all(f.total_degree() == 1 for f in lex.polys)
                point = tuple(int(lex.reduce(e.as_expr())[1]) % 5 for e in edges)
                assert point == rational_second
                counts["single"] += 1
            else:
                assert slope == 0 and first in RICH_FIRST
                degrees = []
                for field, second in residue_points(lex, edges):
                    if field.rank == 2:
                        sign = -1 if first == (0, 3, 0, 0, 0, 2) else 1
                        t_value = 2 if sign == -1 else -1
                        assert second[-1] == field(t_value) and second[-2] == field.generator
                        assert field.generator**2 + sign*2*field.generator - 2 == field.zero
                    lifted = [field(x) for x in first]
                    assert invariant_under_readout_swap(lifted, second)
                    assert jacobian_ranks(field, lifted + second) == (10, 12)
                    degrees.append(field.rank)
                assert sorted(degrees) == [2, 3, 3, 6, 10]
                counts["large"] += 1
        profile = tuple(counts[kind] for kind in ("polar", "degree-four", "unit", "single", "large"))
        assert profile == expected
        print(f"Readout {r}: {sum(profile)} pure columns, certificate and fiber counts {profile}.",
              flush=True)
    print("Rational-direction locus: 49 geometric points, in eleven reduced closed factors.")


if __name__ == "__main__":
    verify()
