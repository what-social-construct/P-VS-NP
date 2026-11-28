"""Give a single affine chart for quadratic kernel directions at five, up to relabeling."""

import argparse
import sys

import sympy as sp
from sympy.polys.rings import ring

from gct_collision_pencil_center import verify_unit_ideal
from gct_collision_pencil_fiber import chart_system
from gct_collision_slice import kernel_from_edges
from gct_permanent_extensions import COORDINATES
from gct_permanent_plucker import OFF_DIAGONAL, pencil_coefficients, tangent_direction, write_msolve_system


def exceptional_stars():
    """Two star companions with total edge sum zero and m3(B)=1."""
    names = ("x0", "x1", "x2", "y0", "y1", "y2", "b", "c", "p", "q", "h", "k")
    algebra, *coordinates = ring(names, sp.GF(5), "grevlex")
    b, c, p, q, h, k = coordinates[6:]
    one, zero = algebra.one, algebra.zero
    kernel = kernel_from_edges((p, q, one-h-k, -one-p-q, h, k))

    def companion(edges, diagonal):
        entries = dict(zip(OFF_DIAGONAL, edges))
        entries.update(zip(((1, 1), (2, 2), (3, 3)), diagonal))
        return tangent_direction(entries[slot] for slot in COORDINATES)

    first = companion((one, b, -one-b, zero, zero, zero), coordinates[:3])
    second = companion((-one, zero, zero, c, one-c, zero), coordinates[3:6])
    coefficients = pencil_coefficients(algebra, [kernel, first, second])
    equations = [value for (i, j, k), value in coefficients.items()
                 if i+j+k >= 2 and j+k <= 2]
    return names, equations


def global_chart():
    """Set m3(B)=1 and choose 01,02 as the identity minor in ker(m3)."""
    names, equations = chart_system((0, 1), global_base=True)
    assert len(names) == 17 and len(equations) == 18
    return names, equations


def verify_boundary(msolve):
    for pivot in range(4, 8):
        verify_unit_ideal(msolve, chart_system((pivot,), global_base=True))
        print(f"Companion pivot {pivot}: reduced basis [1].", flush=True)
    verify_unit_ideal(msolve, exceptional_stars())
    print("Paired star companions: reduced basis [1].")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--emit", action="store_true", help="write the global 17-variable ideal to stdout")
    mode.add_argument("--verify-boundary", metavar="MSOLVE", help="recompute all five boundary unit ideals")
    args = parser.parse_args()
    if args.emit:
        write_msolve_system(*global_chart(), sys.stdout)
    else:
        verify_boundary(args.verify_boundary)
