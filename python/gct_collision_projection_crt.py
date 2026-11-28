"""Recover projected resultants from rows (u, R3(u), R4(u)) or (u, R3(u), R4(u), Ralt(u)).

Entries are packed in F5[w]/(w^8+w^4+3w^2+4w+2), with the constant
coefficient in the lowest base-five digit. Use one row per degree-eight
Frobenius orbit. Exported polynomial coefficients start with the constant term.
"""
import argparse
import json
from pathlib import Path

import numpy as np
from flint import nmod_poly

from gct_collision_quadratic_quotient import Extension, MODULI
from gct_permanent_frobenius import extension_tables

P = 5
DEGREE_BOUNDS = (368*376, 368*384)
ALTERNATE_BOUND = 368*400
ONE = nmod_poly([1], P)


def field():
    assert MODULI[8] == (2, 4, 3, 0, 1, 0, 0, 0)
    _, _, add, mul, _ = extension_tables((3, 0))
    return Extension(8, add, mul)


def representatives(packed, K):
    current = packed.copy()
    least = packed.copy()
    full = np.ones(len(packed), dtype=bool)
    for _ in range(1, 8):
        current = K.power(current, 5)
        least = np.minimum(least, current)
        full &= current != packed
    assert np.array_equal(K.power(current, 5), packed)
    return least, full


def seeds(K):
    elements = np.arange(K.order, dtype=np.int32)
    least, full = representatives(elements, K)
    result = elements[full & (least == elements)]
    assert result.shape == (48750,)
    return result


def powers_of_u(packed, K):
    powers = [np.ones_like(packed), packed]
    for _ in range(2, 9):
        powers.append(K.mul(powers[-1], packed))
    return np.array(powers).T


def from_packed(values):
    return ((values[:, None, :] // (5**np.arange(8))[None, :, None]) % 5).astype(np.int16)


def field_polynomials(packed, rows, K):
    """Recover each minimal polynomial and the values in its own power basis."""
    least, full = representatives(packed, K)
    if not np.all(full) or len(np.unique(least)) != len(least):
        raise ValueError("expected distinct full degree-eight Frobenius orbits")
    powers = powers_of_u(packed, K)
    # Each A has columns 1,u,...,u^7 in the field-generator basis.
    # Solve A*m=-u^8 and A*r=y for all supplied y at once.
    matrix = from_packed(np.column_stack((powers, rows)))
    matrix[:, :, 8] = (-matrix[:, :, 8]) % 5
    original = matrix.copy()
    indices = np.arange(len(packed))
    inverse = np.array([0, 1, 3, 2, 4], dtype=np.int16)
    for j in range(8):
        nz = matrix[:, j:, j] != 0
        if not np.all(np.any(nz, axis=1)):
            raise ValueError("singular power basis")
        pivot = j + np.argmax(nz, axis=1)
        saved = matrix[:, j, :].copy()
        matrix[:, j, :] = matrix[indices, pivot, :]
        matrix[indices, pivot, :] = saved
        row = (matrix[:, j, :] * inverse[matrix[:, j, j]][:, None]) % 5
        matrix -= matrix[:, :, j, None] * row[:, None, :]
        matrix %= 5
        matrix[:, j, :] = row
    solutions = matrix[:, :, 8:]
    assert np.array_equal(original[:, :, :8] @ solutions % 5, original[:, :, 8:])
    polys = [nmod_poly([*map(int, c), 1], 5) for c in solutions[:, :, 0].tolist()]
    residues = [[nmod_poly(v, 5) for v in solutions[:, :, k].tolist()]
                for k in range(1, solutions.shape[2])]
    return polys, residues


def product_tree(polys):
    tree = [polys]
    while len(tree[-1]) > 1:
        layer = tree[-1]
        parents = [a*b for a, b in zip(layer[::2], layer[1::2])]
        if len(layer) % 2:
            parents.append(layer[-1])
        tree.append(parents)
    return tree


def remainders(poly, tree):
    layer = [poly]
    for moduli in reversed(tree[:-1]):
        layer = [layer[j//2] % modulus for j, modulus in enumerate(moduli)]
    return layer


def multipoint_crt(tree, residues):
    # Since F=prod m is squarefree, F'/m' == F/m modulo each m.
    deriv = tree[-1][0].derivative()
    denominators = remainders(deriv, tree)
    weights = []
    for m, denom in zip(tree[0], denominators):
        g, inv, _ = denom.xgcd(m)
        assert g == ONE
        weight = inv * m.derivative() % m
        assert weight * denom % m == m.derivative()
        weights.append(weight)
    results = []
    for residue in residues:
        values = [r*w % m for m, w, r in zip(tree[0], weights, residue)]
        for layer in tree[:-1]:
            parents = [values[i]*layer[i+1] + values[i+1]*layer[i]
                       for i in range(0, len(layer)-1, 2)]
            if len(layer) % 2:
                parents.append(values[-1])
            values = parents
        results.append(values[0])
    return results


def reconstruct(data, K, bounds=DEGREE_BOUNDS):
    if data.ndim != 2 or data.shape[1] != len(bounds)+1 or not np.all((0 <= data) & (data < K.order)):
        raise ValueError("expected one sample parameter and one packed field value per degree bound")
    nfit = max(bounds)//8 + 1
    if len(data) < nfit+1:
        raise ValueError(f"at least {nfit+1} rows required for reconstruction plus a redundant orbit")
    moduli, residues = field_polynomials(data[:, 0].astype(np.int32), data[:, 1:].astype(np.int32), K)
    fit = product_tree(moduli[:nfit])
    candidates = multipoint_crt(fit, [r[:nfit] for r in residues])
    check = product_tree(moduli[nfit:])
    for i, poly in enumerate(candidates):
        if poly.degree() > bounds[i]:
            raise ValueError(f"degree {poly.degree()} of column {i+1} exceeds {bounds[i]}")
        assert remainders(poly, fit) == residues[i][:nfit]
        if remainders(poly, check) != residues[i][nfit:]:
            raise ValueError(f"redundant out-of-sample values failed for column {i+1}")
    return candidates


def simulate(K, count):
    # Test the actual degree bounds and highest coefficients. The degree of
    # the known gcd is 13 and the primitive cofactors are coprime by construction.
    u = nmod_poly([0, 1], P)
    common = u**13 + 3*u**2 + 1
    coefficients = np.random.default_rng(2026).integers(0, 5, DEGREE_BOUNDS[0]-13)
    a = nmod_poly(coefficients.tolist() + [1], 5)
    b = a*u**(DEGREE_BOUNDS[1]-DEGREE_BOUNDS[0]) + 1
    targets = [a*common, b*common]
    points = seeds(K)[:count]
    powers = powers_of_u(points, K)
    mods, _ = field_polynomials(points, np.empty((count, 0), dtype=np.int32), K)
    tree = product_tree(mods)
    cols = []
    for t in targets:
        rems = remainders(t, tree)
        numbers = np.array([[int(f[j]) for j in range(8)] for f in rems], dtype=np.int32)
        total = np.zeros(count, dtype=np.int32)
        for j in range(8):
            total = K.add(total, K.mul(numbers[:, j], powers[:, j]))
        cols.append(total)
    data = np.column_stack((points, *cols))
    recovered = reconstruct(data, K)
    assert recovered == targets
    assert recovered[0].gcd(recovered[1]) == common
    return data


def check_resultants(polys, expected=False):
    """Verify a Bézout identity and the complete factorization of the gcd."""
    first, second = polys
    gcd, a, b = first.xgcd(second)
    assert a*first + b*second == gcd
    if not gcd:
        raise ValueError("both projected polynomials vanish identically")
    unit, factors = gcd.factor()
    reconstructed = nmod_poly([int(unit)], P)
    for factor, multiplicity in factors:
        reconstructed *= factor**multiplicity
        assert factor[factor.degree()] == 1
    assert reconstructed == gcd
    factors.sort(key=lambda pair: (pair[0].degree(), pair[1], list(map(int, pair[0].coeffs()))))
    pattern = [(factor.degree(), multiplicity) for factor, multiplicity in factors]
    if expected:
        assert [f.degree() for f in polys] == [138339, 141300]
        assert gcd.degree() == 16797
        assert pattern == [(1, 8), (1, 21), (6, 8), (8, 8), (14, 8),
                           (49, 8), (130, 8), (1889, 8)]
        assert factors[0][0] == nmod_poly([2, 1], P)
        assert factors[1][0] == nmod_poly([3, 1], P)
    print(f"Projected degrees {first.degree()}, {second.degree()}; gcd degree {gcd.degree()}.")
    print(f"Factor degrees and multiplicities: {pattern}.")
    return gcd, factors, (a, b)


def intersect_alternate(previous, alternate, expected):
    """Intersect the first gcd with the independent-covector projection."""
    joint, factors, multipliers = check_resultants((previous, alternate))
    if expected:
        u = nmod_poly([0, 1], P)
        assert alternate.degree() == 147079
        assert joint == (u+2)**4*(u+3)**4
    return joint, factors, multipliers


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--emit-reps", type=Path, help="write canonical degree-eight sample parameters")
    group.add_argument("--input", type=Path, help="read packed u, R3, R4 and optionally Ralt")
    group.add_argument("--self-test", action="store_true", help="test both maximal degrees with a known gcd")
    parser.add_argument("--output", type=Path, help="write reconstructed polynomials or synthetic sample rows")
    parser.add_argument("--alternate", type=Path, help="intersect with an alternate projection (u, Ralt(u), 1)")
    parser.add_argument("--count", type=int, default=17900, help="number of parameters to generate")
    parser.add_argument("--check-first", action="store_true", help="verify the computed first projection")
    opts = parser.parse_args()
    if not __debug__:
        raise RuntimeError("the CRT verifier requires Python assertions")
    if not 1 <= opts.count <= 48750:
        parser.error("--count must be between 1 and 48750")
    if (opts.alternate or opts.check_first) and opts.input is None:
        parser.error("--alternate and --check-first require --input")
    if opts.self_test and opts.count < max(DEGREE_BOUNDS)//8+2:
        parser.error("--self-test requires at least 17,666 orbits")
    K = field()
    if opts.emit_reps:
        np.savetxt(opts.emit_reps, seeds(K)[:opts.count], fmt="%d")
    elif opts.self_test:
        data = simulate(K, opts.count)
        if opts.output:
            np.savetxt(opts.output, data, fmt="%d")
        print(f"Recovered synthetic polynomials of degrees {DEGREE_BOUNDS} and their degree-13 gcd.")
    else:
        data = np.loadtxt(opts.input, dtype=np.int64, ndmin=2)
        alternate = None
        if data.shape[1] == 4:
            if opts.alternate:
                parser.error("the four-column input already includes the alternate projection")
            first, second, alternate = reconstruct(data, K, bounds=(*DEGREE_BOUNDS, ALTERNATE_BOUND))
            polys = [first, second]
        else:
            polys = reconstruct(data, K)
            if opts.alternate:
                rows = np.loadtxt(opts.alternate, dtype=np.int64, ndmin=2)
                alternate, control = reconstruct(rows, K, bounds=(ALTERNATE_BOUND, 0))
                if control != ONE:
                    parser.error("the third column of --alternate must be one")
        gcd, factors, multipliers = check_resultants(polys, expected=opts.check_first)
        if alternate is not None:
            joint, joint_factors, joint_multipliers = intersect_alternate(gcd, alternate, opts.check_first)
        if opts.output:
            record = {key: list(map(int, f.coeffs())) for key, f in zip(("R3", "R4", "gcd"), [*polys, gcd])}
            record["bezout_R3_R4"] = [list(map(int, f.coeffs())) for f in multipliers]
            record["factors"] = [{"multiplicity": m, "coefficients": list(map(int, f.coeffs()))}
                                 for f, m in factors]
            if alternate is not None:
                record["Ralt"] = list(map(int, alternate.coeffs()))
                record["joint_gcd"] = list(map(int, joint.coeffs()))
                record["bezout_gcd_Ralt"] = [list(map(int, f.coeffs())) for f in joint_multipliers]
                record["joint_factors"] = [{"multiplicity": m, "coefficients": list(map(int, f.coeffs()))}
                                           for f, m in joint_factors]
            opts.output.write_text(json.dumps(record, separators=(",", ":")) + "\n")

if __name__ == "__main__":
    main()
