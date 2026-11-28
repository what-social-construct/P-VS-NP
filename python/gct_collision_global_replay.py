"""Replay the unrestricted quadratic common-line exclusion from the two sample files."""

import argparse
import gzip
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def replay(work, output):
    def python(script, *args):
        subprocess.run([sys.executable, HERE / script, *args], check=True)

    def compile_cpp(source, executable):
        subprocess.run(["c++", "-O3", "-std=c++17", ROOT / source, "-o", executable],
                       check=True)

    evaluator = work / "sections"
    worker = work / "resultants"
    compile_cpp("gct_common_line_resultants.cpp", evaluator)
    compile_cpp("gct_quotient_norm_fibers.cpp", worker)
    boundary = work / "boundary.txt"
    with (HERE / "data/common_line_total_zero_f5_7.txt").open("rb") as src, boundary.open("wb") as dst:
        subprocess.run([evaluator, "--total-zero"], stdin=src, stdout=dst, check=True)
    python("gct_collision_total_zero.py", boundary)
    python("gct_collision_quotient_coordinates.py")

    samples = work / "global-samples.txt"
    with gzip.open(HERE / "data/common_line_global_samples_f5_7.txt.gz", "rb") as src, samples.open("wb") as dst:
        shutil.copyfileobj(src, dst)
    for name, mode, flags in (
        ("primary", "--global-slices", []),
        ("vertex", "--global-squared-slices", ["--squared"]),
        ("edge", "--global-edge-slices", ["--edge"]),
    ):
        slices = work / (name + ".txt")
        with samples.open("rb") as src, slices.open("wb") as dst:
            subprocess.run([evaluator, mode], stdin=src, stdout=dst, check=True)
        python("gct_collision_global_sections.py", slices, *flags, "--emit", work / (name + ".json"))

    python("gct_collision_global_norms.py", work / "primary.json",
           "--alternate", work / "vertex.json", "--edge", work / "edge.json", "--prepare", work)
    values = work / "projections.txt"
    with values.open("wb") as dst:
        subprocess.run([worker, work, "d3", "d4", "dalt"], stdout=dst, check=True)
    python("gct_collision_projection_crt.py", "--input", values, "--check-first",
           *(["--output", output] if output else []))
    print("Verified the empty unrestricted quadratic common-line quotient at five.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="save the projected polynomials and Bézout data")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="gct-collision-") as directory:
        replay(Path(directory), args.output)
