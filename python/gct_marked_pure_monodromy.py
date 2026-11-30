"""Verify the degree-24 projection and Frobenius fibers of all pure level directions."""

import argparse

import sympy as sp
from sympy.polys.rings import ring

from gct_marked_direction_slice import fixed_edges
from gct_permanent_plucker import pencil_coefficients
from gct_permanent_readout_graph import graph_direction


def check_projection_and_negative_component():
    """Check the full tangent chart, its center, and the negative eigenplane."""
    full, a, b, x, c, p, q, u, v, w = ring("a,b,x,c,p,q,u,v,w", sp.GF(5))
    edges = (x, u+p, v+q, u-p, v-q, w)
    direction = graph_direction(full, edges, (a+c, a-c, b))
    assert (edges[1]-edges[3])/2 == p and (edges[1]+edges[3])/2 == u
    assert (edges[2]-edges[4])/2 == q and (edges[2]+edges[4])/2 == v
    center = [(z, full.zero) for z in (a, b, x, c, p, q)]
    expected = graph_direction(full, fixed_edges(full.zero, u, v, w), (0, 0, 0))
    assert all(entry.compose(center) == expected[slot] for slot, entry in direction.items())

    algebra, u, v, w = ring("u,v,w", sp.GF(5), "grevlex")
    mark = graph_direction(algebra, fixed_edges(algebra.zero, u, v, w), (0, 0, 0))
    forms = pencil_coefficients(algebra, (mark,))
    basis = sp.groebner([f.as_expr() for f in forms.values()], *algebra.symbols,
                        modulus=5, order="grevlex")
    leaders = {p.LM(order="grevlex").exponents for p in basis.polys}
    assert {(2, 0, 0), (0, 4, 0), (0, 0, 6)} <= leaders

    for field in (sp.QQ, sp.GF(5)):
        algebra, a, u, v = ring("a,u,v", field)
        mark = graph_direction(algebra, (0, u, v, -u, -v, 0), (a, -a, 0))
        assert pencil_coefficients(algebra, (mark,)) == {
            (2, 0, 0): -2*a*a + 8*(u*u + u*v + v*v),
            (4, 0, 0): 4*u*u*v*v,
        }


def squarefree_degrees(basis, variable, show_factors):
    """Factor the univariate eliminant and verify squarefreeness and reconstruction."""
    eliminant = sp.Poly(basis[-1], variable, modulus=5)
    assert eliminant.gcd(eliminant.diff()).degree() == 0
    unit, factors = eliminant.factor_list()
    product = sp.Poly(unit, variable, modulus=5)
    for factor, multiplicity in factors:
        assert multiplicity == 1 and factor.is_irreducible
        product *= factor
    assert product == eliminant
    if show_factors:
        for factor, _ in factors:
            print(f"  {factor.as_expr()}")
    return sorted(p.degree() for p, _ in factors)


def fiber_degrees(base_coefficients, show_factors, readout_slope=0):
    """Recover all coordinates from w and factor the separable fiber over F5."""
    algebra, u, v, x, w = ring("u,v,x,w", sp.GF(5), "grevlex")
    base = sum((c*x**i for i, c in enumerate(base_coefficients)), algebra.zero)
    base_degree = base.degree(x)
    assert sp.Poly(base.as_expr(), algebra.symbols[2], modulus=5).is_irreducible

    mark = graph_direction(algebra, fixed_edges(x, u, v, w), (1, 1, 1 + readout_slope*x))
    forms = [f.as_expr() for f in pencil_coefficients(algebra, (mark,)).values()]
    basis = sp.groebner([*forms, base.as_expr()], *algebra.symbols,
                        modulus=5, order="grevlex").fglm("lex")
    degree = 24 * base_degree
    assert [p.LM().exponents for p in basis.polys] == [
        (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, degree),
    ]
    absolute = squarefree_degrees(basis, algebra.symbols[-1], show_factors)
    assert all(n % base_degree == 0 for n in absolute)
    relative = [n // base_degree for n in absolute]
    print(f"At b=1+({readout_slope})x and {base.as_expr()}=0: "
          f"absolute degrees {absolute}, relative degrees {relative}.")
    return relative


def eligible_plane_degrees(a, b, c, show_factors):
    """Specialize the eligible graph x=b, p=c, q=a-b at the given readout."""
    algebra, u, v, w = ring("u,v,w", sp.GF(5), "grevlex")
    edges = (algebra(b), u+c, v+a-b, u-c, v-a+b, w)
    mark = graph_direction(algebra, edges, (a+c, a-c, b))
    forms = [f.as_expr() for f in pencil_coefficients(algebra, (mark,)).values()]
    basis = sp.groebner(forms, *algebra.symbols, modulus=5, order="grevlex").fglm("lex")
    assert [f.LM().exponents for f in basis.polys] == [(1, 0, 0), (0, 1, 0), (0, 0, 24)]
    degrees = squarefree_degrees(basis, algebra.symbols[-1], show_factors)
    print(f"At graph x=b, p=c, q=a-b and (a,b,c)={(a,b,c)}: {degrees}.")
    return degrees


def verify(show_factors=False):
    if not __debug__:
        raise RuntimeError("the certificate requires Python assertions")
    check_projection_and_negative_component()
    assert fiber_degrees((3, 0, 1), show_factors) == [24]
    assert fiber_degrees((1, 3, 1, 1), show_factors) == [1, 1, 1, 2, 19]
    first = fiber_degrees((0, 1), show_factors, readout_slope=-1)
    second = fiber_degrees((1, 1), show_factors, readout_slope=-1)
    assert first == [1, 3, 3, 17] and second == [2, 22]
    sums = {0}
    for length in first:
        sums |= {value + length for value in sums}
    assert sums.isdisjoint(second)
    assert eligible_plane_degrees(1, 2, 4, show_factors) == [24]
    assert eligible_plane_degrees(1, 3, 3, show_factors) == [1, 23]
    assert eligible_plane_degrees(1, 0, 1, show_factors) == [3, 5, 16]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--show-factors", action="store_true",
                        help="print the monic irreducible factors in the edge w over F5")
    verify(parser.parse_args().show_factors)
