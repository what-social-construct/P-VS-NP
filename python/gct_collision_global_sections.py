"""Recover necessary common-line equations on the global a=1 vertex quotient.

The inputs are b, secondary index, c exponent and packed coefficient values
in F_(5^7). The global C++ slice modes emit three values for G2,G3,G4 or
one for H2 or E2. Each output section uses the six blocks 1,m,M,o,m²,M*o.
Coefficients within a block are indexed by the power of c, then the power of b.
"""

import argparse
import json
from pathlib import Path

import numpy as np
from flint import nmod_mat

from gct_common_line_image_algebra import SampleField


WEIGHTS = (368, 376, 384)
BASIS_WEIGHTS = (0, 3, 4, 5, 6, 9)


def slice_data(path, field, weights):
    """Check the full set of coefficient slots and distinguish the b-orbits."""
    indices = [(i, j) for i, weight in enumerate(BASIS_WEIGHTS)
               for j in range((max(weights)-weight)//3+1)]
    count = len(indices)
    width = 3+len(weights)
    data = np.loadtxt(path, dtype=np.int64, ndmin=2)
    assert data.shape == (30*count, width) and np.all((data >= 0) & (data < field.size))
    groups = data.astype(np.int32).reshape(30, count, width)
    bases = groups[:, 0, 0]
    assert np.all(groups[:, :, 0] == bases[:, None])
    assert np.all(groups[:, :, 1:3] == np.array(indices)[None, :, :])
    conjugates = set()
    values = bases
    for _ in range(7):
        conjugates.update(map(int, values))
        values = field.power(values, 5)
    assert len(conjugates) == 210
    return bases, indices, groups[:, :, 3:].reshape(30, -1)


def recover(slices, emit=None, auxiliary=None):
    if not __debug__:
        raise RuntimeError("run the section verifier with Python assertions enabled")
    field = SampleField()
    weights = (400,) if auxiliary else WEIGHTS
    names = (auxiliary,) if auxiliary else ("G2", "G3", "G4")
    bases, indices, samples = slice_data(slices, field, weights)
    max_degree = max(weights)//2
    powers = [np.ones_like(bases)]
    for _ in range(max_degree):
        powers.append(field.mul(powers[-1], bases))
    packed = np.column_stack([*powers, samples])
    digits = np.concatenate([(packed//5**i) % 5 for i in range(7)])
    echelon, rank = nmod_mat(*digits.shape, digits.ravel().tolist(), 5).rref()
    assert rank == max_degree+1 and all(echelon[i, i] == 1 for i in range(rank))

    sections = {key: [[] for _ in BASIS_WEIGHTS] for key in names}
    for row, (secondary, c_power) in enumerate(indices):
        for k, weight in enumerate(weights):
            b_coefficients = [int(echelon[i, rank+len(weights)*row+k]) for i in range(rank)]
            while b_coefficients and not b_coefficients[-1]:
                b_coefficients.pop()
            bound = weight-BASIS_WEIGHTS[secondary]-3*c_power
            assert not b_coefficients or 2*(len(b_coefficients)-1) <= bound
            block = sections[names[k]][secondary]
            assert len(block) == c_power
            block.append(b_coefficients)
    for blocks in sections.values():
        for c_coefficients in blocks:
            while c_coefficients and not c_coefficients[-1]:
                c_coefficients.pop()
    if emit is not None:
        Path(emit).write_text(json.dumps(sections, separators=(",", ":"))+"\n", encoding="utf-8")
    print(f"Verified global weights {weights} from 210 distinct b-values (rank {rank}).")
    return sections


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("slices", type=Path)
    parser.add_argument("--emit", metavar="FILE", type=Path,
                        help="write the recovered sections as coefficient arrays over F5")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--squared", action="store_const", dest="auxiliary", const="H2",
                      help="recover H2 from the squared vertex-sum hyperplane")
    mode.add_argument("--edge", action="store_const", dest="auxiliary", const="E2",
                      help="recover E2 from the edge-pairing hyperplane")
    args = parser.parse_args()
    recover(args.slices, args.emit, args.auxiliary)
