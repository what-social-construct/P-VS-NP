"""Check geometric exclusions for permutation eigendirections of the permanent at five."""

import argparse
from itertools import product
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import sympy as sp
from sympy.polys.rings import ring

from gct_collision_slice import kernel_from_edges
from gct_permanent_marked_readout import normalize
from gct_permanent_plucker import pencil_coefficients, write_msolve_system
from gct_permanent_readout_graph import graph_direction


# The marks are fixed by (01), and we can still interchange vertices 2 and 3.
# The fourth readout coordinate is minus the sum of the displayed three.
CASES = {
    "0": ((1, 1, 0), (0, 1, 2)),
    "1": ((1, 1, 1), (0, 1, 0)),
    "4": ((1, 1, 4), (1, 1, 1)),
    "infinity": ((0, 0, 1), (0, 1, 0)),
}


def fixed_edges(x, u, v, w):
    """Edges 01,02,03,12,13,23 of a (01)-fixed symmetric matrix."""
    return x, u, v, u, v, w


def transposition_system(case):
    """Twelve binary pencil coefficients on the fixed marked family and a companion."""
    r, q = CASES[case]
    assert normalize(r) != normalize(q)
    names = ("x", "u", "v", "w", "a", "b", "c", "d", "e", "f")
    algebra, x, u, v, w, *free = ring(names, sp.GF(5), "grevlex")
    marked = graph_direction(algebra, fixed_edges(x, u, v, w), r)
    companion = graph_direction(algebra, free, q)
    equations = pencil_coefficients(algebra, (marked, companion))
    assert set(equations) == {(d-j, j, 0) for d in (2, 3, 4) for j in range(d+1)}
    return names, list(equations.values())


EVEN_CASES = ("three-cycle", "double-negative", "double-positive")


def companion_system(case):
    if case in CASES:
        return transposition_system(case)
    free_names = ("a", "b", "c", "d", "e", "f")
    q = (0, 1, 0)
    modulus = None
    if case == "double-positive":
        names = ("x", "y", "j", "w") + free_names
        algebra, x, y, j, w, *free = ring(names, sp.GF(5), "grevlex")
        r = (1, 1, 4)
        edges = (x, y, j, j, y, w)
        permutation, eigenvalue = (1, 0, 3, 2), algebra.one
    else:
        names = ("x", "y", "h") + free_names
        algebra, x, y, h, *free = ring(names, sp.GF(5), "grevlex")
        if case == "three-cycle":
            k = -1 - h
            modulus = h*h + h + 1
            r = (1, h, k)
            edges = (x, k*x, y, h*x, h*y, k*y)
            permutation, eigenvalue = (1, 2, 0, 3), h
        elif case == "double-negative":
            r = (algebra.one, -algebra.one, h)
            edges = (algebra.zero, x, y, -y, -x, algebra.zero)
            permutation, eigenvalue = (1, 0, 3, 2), -algebra.one
        else:
            raise ValueError(f"unknown symmetry case {case}")

    marked = graph_direction(algebra, edges, r)
    for (i, j), entry in marked.items():
        image = tuple(sorted((permutation[i], permutation[j])))
        difference = marked[image] - eigenvalue*entry
        if modulus is not None:
            difference = difference.rem([modulus])
        assert not difference
    companion = graph_direction(algebra, free, q)
    equations = list(pencil_coefficients(algebra, (marked, companion)).values())
    if modulus is not None:
        equations = [f.rem([modulus]) for f in equations] + [modulus]
    return names, [f for f in equations if f]


def verify_companion(executable, case):
    names, equations = companion_system(case)
    with TemporaryDirectory() as directory:
        source = Path(directory) / "companion.ms"
        result = source.with_suffix(".out")
        with source.open("w") as stream:
            write_msolve_system(names, equations, stream)
        subprocess.run([executable, "-f", str(source), "-o", str(result),
                        "-t", "1", "-g", "2", "-l", "2"], check=True)
        header, _, body = result.read_text().partition("[")
    assert "#Reduced Groebner basis data" in header and body.strip().endswith("]:")
    basis = {f.strip() for f in body.strip()[:-2].split(",")}
    if case == "double-positive":
        assert {"1*x^1", "1*j^1", "1*w^1"} <= basis
        # Relabeling by (01) exchanges y and j, so all six marked edges vanish.
        algebra = equations[0].ring
        diagonal = graph_direction(algebra, (algebra.zero,)*6, (1, 1, 4))
        assert pencil_coefficients(algebra, (diagonal,))[2, 0, 0] == algebra.one
        print("Double-positive companion basis contains x, j, w.", flush=True)
    else:
        assert basis == {"1"}
        print(f"Symmetry case {case}: companion basis [1].", flush=True)


def verify_readout_cover():
    fixed = {normalize((a, a, b, (-2*a-b) % 5))
             for a, b in product(range(5), repeat=2) if a or b}
    covered = set()
    for triple, _ in CASES.values():
        a, _, b = triple
        c = -sum(triple) % 5
        covered.update((normalize((a, a, b, c)), normalize((a, a, c, b))))
    assert len(fixed) == 6 and fixed == covered


def verify_negative_marks():
    """The pure negative eigendirections with nonzero corrected readout are all rational."""
    algebra, u, v = ring("u,v", sp.GF(5), "lex")
    edges = (algebra.zero, u, v, -u, -v, algebra.zero)
    marked = graph_direction(algebra, edges, (1, 4, 0))
    coefficients = pencil_coefficients(algebra, (marked,))
    basis = sp.groebner([f.as_expr() for f in coefficients.values()], *algebra.symbols,
                        order="lex", modulus=5)
    u, v = algebra.symbols
    assert list(basis) == [u**2 + u*v + v**2 + 1, u*v**2 - v**5 - v**3, v**6 + 2*v**4 + v**2]
    assert sp.Poly(basis[-1] - v**2*(v-2)**2*(v+2)**2, v, modulus=5).is_zero
    for value, expected in ((0, u**2+1), (2, u), (3, u)):
        fiber = sp.groebner([f.subs(v, value) for f in basis], u, modulus=5)
        assert list(fiber) == [expected]
    assert sp.Poly(u**2 + 1 - (u-2)*(u+2), u, modulus=5).is_zero


def verify_pure_curve():
    """Check the common leading system and one reduced extension-valued fiber."""
    algebra, u, v, w = ring("u,v,w", sp.GF(5), "grevlex")
    infinity = kernel_from_edges(fixed_edges(algebra.zero, u, v, w))
    initial_forms = pencil_coefficients(algebra, (infinity,))
    basis = sp.groebner([f.as_expr() for f in initial_forms.values()], *algebra.symbols,
                        modulus=5, order="grevlex")
    leaders = {p.LM(order="grevlex").exponents for p in basis.polys}
    assert {(2, 0, 0), (0, 4, 0), (0, 0, 6)} <= leaders
    # A fixed x and readout change only lower-degree terms in u,v,w.
    # The three leading forms therefore rule out all points at infinity.
    for r, _ in CASES.values():
        marked = graph_direction(algebra, fixed_edges(algebra(2), u, v, w), r)
        coeffs = pencil_coefficients(algebra, (marked,))
        for key, form in initial_forms.items():
            leading = {exponent: c for exponent, c in coeffs[key].items()
                       if sum(exponent) == key[0]}
            assert algebra.from_dict(leading) == form

    mark = graph_direction(algebra, fixed_edges(algebra(2), u, v, w), CASES["1"][0])
    equations = [f.as_expr() for f in pencil_coefficients(algebra, (mark,)).values()]
    lex = sp.groebner(equations, *algebra.symbols, modulus=5, order="grevlex").fglm("lex")
    assert [p.LM().exponents for p in lex.polys] == [(1, 0, 0), (0, 1, 0), (0, 0, 24)]
    univariate = sp.Poly(lex[-1], algebra.symbols[-1], modulus=5)
    factors = univariate.factor_list()[1]
    assert sorted((f.degree(), m) for f, m in factors) == [(2, 1), (2, 1), (20, 1)]
    print("The pure fixed-readout curves have no projective points at infinity over x.")
    print("At r=(1,1,1,2), x=2: 24 reduced marked directions, with closed degrees 2,2,20.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("the slice verifier requires Python assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--emit", choices=(*CASES, *EVEN_CASES), help="write one companion ideal in msolve format")
    modes.add_argument("--msolve", metavar="EXECUTABLE", help="recompute all seven companion bases")
    args = parser.parse_args()
    if args.emit:
        write_msolve_system(*companion_system(args.emit), sys.stdout)
    else:
        verify_readout_cover()
        verify_negative_marks()
        verify_pure_curve()
        if args.msolve:
            for case in (*CASES, *EVEN_CASES):
                verify_companion(args.msolve, case)
