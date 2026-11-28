"""Emit the graph defining the reduced finite quotient of quadratic kernel directions.

Eliminate the first 17 variables in the emitted characteristic-five ideal.
The radical of the elimination ideal in the five output variables defines the
quotient. In degree mode the two output variables are a parameter and a
linear projection; the squarefree monic eliminant over F5(t) counts the
geometric quotient points by its degree. Generating the input does not run
the unrestricted elimination.
"""

import argparse
import sys

import sympy as sp
from sympy.polys.rings import ring

from gct_collision_global_chart import global_chart
from gct_collision_quotient_coordinates import direction_coordinates
from gct_permanent_plucker import write_msolve_system


OUTPUT_WEIGHTS = (2, 3, 3, 5, 4)


def homogeneous_outputs(edges):
    """Return a and the numerators for the a=1 projective quotient chart."""
    (a, b, c, m, o), vertex_product = direction_coordinates(edges)
    return a, (b, c, m, o, vertex_product)


def projective_values(edges):
    a, numerators = homogeneous_outputs(edges)
    if not a:
        raise ValueError("the total edge sum must be nonzero on this chart")
    return [v/a**w for v, w in zip(numerators, OUTPUT_WEIGHTS)]


def graph_system(degree_mode=False):
    chart_names, incidence = global_chart()
    outputs = ("t", "z") if degree_mode else ("qb", "qc", "qm", "qo", "qM")
    names = (*chart_names, *outputs)
    algebra, *variables = ring(names, sp.GF(5), "grevlex")
    prefix = len(chart_names)
    equations = [f.set_ring(algebra) for f in incidence]
    b01, b02, b12, b13, b23 = variables[prefix-5:prefix]
    edges = (b01, b02, 1-b13-b23, b12, b13, b23)
    a, numerators = homogeneous_outputs(edges)
    # The total-zero exclusion makes a a unit on the entire flag chart.
    if degree_mode:
        t, z = variables[prefix:]
        equations.append(a**5*z-sum(a**(5-w)*v*t**j
                                     for j, (v, w) in enumerate(zip(numerators, OUTPUT_WEIGHTS))))
    else:
        equations.extend(a**w*h-v for h, v, w in zip(variables[prefix:], numerators, OUTPUT_WEIGHTS))
    return names, equations


def verify_graph():
    """Check the graph against actual finite-field directions and their Frobenius orbits."""
    from gct_collision_direction import relabelings
    from gct_collision_stabilizers import stabilized_directions

    # The representative fixed loci have nonempty pure support and no common
    # line. Their 216 labeled points give an independent 18-orbit projection
    # control before imposing the companion equations.
    factors = set()
    for _, field, edges in stabilized_directions():
        values = projective_values(edges)
        for image in relabelings(edges):
            scaled = [v*field.generator for v in image]
            assert projective_values(scaled) == values
        # Compress a geometric orbit to the product of its distinct linear
        # forms z - sum_j h_j t^j. Prime-field coefficients allow comparison
        # between the different residue fields.
        polynomial_ring, t, z = ring("t,z", field)
        polynomial = polynomial_ring.one
        conjugate = values
        for period in range(1, field.rank+1):
            polynomial *= z-sum(polynomial_ring(v)*t**j for j, v in enumerate(conjugate))
            conjugate = [v**5 for v in conjugate]
            if conjugate == values:
                break
        assert conjugate == values
        coefficients = []
        for monomial, value in sorted(polynomial.items()):
            assert value**5 == value
            coefficients.append((monomial, int(value.rep.to_list()[-1]) % 5))
        factors.add((period, tuple(coefficients)))
    assert sum(d for d, _ in factors) == 18
    for degree_mode, sizes in ((False, (22, 23)), (True, (19, 19))):
        names, equations = graph_system(degree_mode)
        assert (len(names), len(equations)) == sizes
    print(f"Verified five projective coordinates and both graph presentations. "
          f"Pure stabilizer control: 18 geometric orbits with closed-point degrees "
          f"{sorted(d for d, _ in factors)}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--emit-image", action="store_true", help="write the five-coordinate graph")
    mode.add_argument("--emit-degree", action="store_true", help="write the two-variable projection graph")
    args = parser.parse_args()
    if args.emit_image or args.emit_degree:
        write_msolve_system(*graph_system(args.emit_degree), sys.stdout)
    else:
        if not __debug__:
            raise RuntimeError("the certificate requires Python assertions")
        verify_graph()
