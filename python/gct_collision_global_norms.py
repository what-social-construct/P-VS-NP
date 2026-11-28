"""Compute norms and projection inputs on the a=1 pure quotient over F5.

After reconstructing primary.json, squared.json, and edge.json with
gct_collision_global_sections.py, run

    python3 python/gct_collision_global_norms.py primary.json \
        --alternate squared.json --edge edge.json --prepare projection

The terminal rank checks need all three section files. The optional output
directory contains coefficient grids and 20,000 Frobenius representatives
with little-endian uint32 specialization rows in ascending b-degree. Pass
it to the native worker as `gct_quotient_norm_fibers projection d3 d4 dalt`.
"""

import argparse
import json
from pathlib import Path

import numpy as np
from flint import nmod_mat, nmod_poly

from gct_collision_quadratic_quotient import Extension
from gct_collision_quotient_coordinates import pure_module_products
from gct_common_line_image_algebra import determinant
from gct_permanent_frobenius import extension_tables


BASIS_WEIGHTS = (0, 3, 4, 5, 6, 9)
# Substitute b=x, c=x^1153. A coefficient of the final three norms has
# b-degree <= 6*384/2=1152, and each required trace has a smaller bound.
# Bareiss intermediates may exceed that bound: substitution is a ring
# map, and we decode only the final polynomial, with its known weight.
STRIDE = 1153
ZERO = nmod_poly([], 5)
ONE = nmod_poly([1], 5)


def packed(terms):
    coefficients = [0]*(1+max(terms, default=-1))
    for exponent, value in terms.items():
        coefficients[exponent] = int(value) % 5
    return nmod_poly(coefficients, 5)


def product_table():
    """Apply a=1 and the Kronecker substitution to the six-basis product table."""
    table = {}
    for pair, row in pure_module_products().items():
        converted = []
        for polynomial in row:
            terms = {}
            for (_, b, c), value in polynomial.items():
                index = b+STRIDE*c
                terms[index] = (terms.get(index, 0)+int(value)) % 5
            converted.append(packed(terms))
        table[pair] = converted
    return table


def multiplication_matrix(section, table, weight):
    """Read the six secondary blocks, in ascending c and b degree."""
    if len(section) != 6:
        raise ValueError("expected six secondary blocks in each section")
    blocks = []
    for basis_weight, block in zip(BASIS_WEIGHTS, section):
        terms = {}
        for c, coefficients in enumerate(block):
            for b, value in enumerate(coefficients):
                if not 0 <= value < 5:
                    raise ValueError("coefficient outside F5")
                if value:
                    assert 2*b+3*c+basis_weight <= weight
                    terms[b+STRIDE*c] = value
        blocks.append(packed(terms))
    return [[sum((value*table[k,j][i] for k,value in enumerate(blocks)), ZERO)
             for j in range(6)] for i in range(6)]


def determinant_and_derivative(matrix, direction):
    """Compute det(A) and tr(adj(A)B) by Bareiss over the dual numbers."""
    a = [row.copy() for row in matrix]
    da = [row.copy() for row in direction]
    previous, derivative = ONE, ZERO
    sign = 1
    for k in range(len(a)-1):
        # The starting generic section has nonzero norm.
        pivot = next(i for i in range(k,len(a)) if a[i][k])
        if pivot != k:
            a[k], a[pivot] = a[pivot], a[k]
            da[k], da[pivot] = da[pivot], da[k]
            sign = -sign
        for i in range(k+1,len(a)):
            for j in range(k+1,len(a)):
                value = a[k][k]*a[i][j]-a[k][j]*a[i][k]
                slope = (da[k][k]*a[i][j]+a[k][k]*da[i][j]
                         -da[k][j]*a[i][k]-a[k][j]*da[i][k])
                if k:
                    value, remainder = divmod(value, previous)
                    assert not remainder
                    slope, remainder = divmod(slope-value*derivative, previous)
                    assert not remainder
                a[i][j], da[i][j] = value, slope
        previous, derivative = a[k][k], da[k][k]
    return sign*a[-1][-1], sign*da[-1][-1]


def grid(polynomial, weight):
    """Recover the bivariate coefficient array [c,b], checking its weight bound."""
    assert weight//2 < STRIDE
    values = np.fromiter(map(int,polynomial.coeffs()), dtype=np.uint8)
    result = np.zeros(STRIDE*((len(values)+STRIDE-1)//STRIDE), dtype=np.uint8)
    result[:len(values)] = values
    result = result.reshape(-1,STRIDE)
    c,b = np.nonzero(result)
    assert len(c) and np.all(2*b+3*c <= weight)
    return result[:max(c)+1,:max(b)+1].copy()


def shear(coefficients):
    """Change c to u-b; return [b,u] in ascending powers of both variables."""
    c,b = np.nonzero(coefficients)
    degree = max(c+b)
    result = np.zeros((degree+1,max(c)+1), dtype=np.uint8)
    shift = nmod_poly([4,1],5)
    for d in range(degree+1):
        # On the homogeneous part of degree d, c/b becomes u/b-1.
        powers = np.arange(max(0,d-coefficients.shape[1]+1),min(d+1,coefficients.shape[0]))
        row = np.zeros(min(d+1,coefficients.shape[0]), dtype=np.uint8)
        row[powers] = coefficients[powers,d-powers]
        changed = nmod_poly(list(map(int,row)),5)(shift)
        values = np.fromiter(map(int,changed.coeffs()), dtype=np.uint8)
        indices = np.arange(len(values))
        result[d-indices,indices] = values
    return result


def specialize_prime(grid, scalar):
    """Evaluate the inner variable of a coefficient grid over the prime field."""
    return nmod_poly([int(nmod_poly(list(map(int,row)),5)(scalar)) for row in grid],5)


def diagonal_fiber(coefficients, u):
    """Specialize on the entire line c=u-b in the bivariate base."""
    c = nmod_poly([u,-1],5)
    value = ZERO
    for row in coefficients[::-1]:
        value = value*c+nmod_poly(list(map(int,row)),5)
    return value


def verify_base_cuts(norms, matrices, table):
    # A common factor involving c would survive at this degree-preserving
    # specialization. Pure b factors are ruled out by the c-coefficient content.
    content = ZERO
    for row in norms['n2']:
        content = content.gcd(nmod_poly(list(map(int,row)),5))
        if content == ONE:
            break
    assert content == ONE
    specialized = [specialize_prime(norms[key],3) for key in ('n2','n3','n4')]
    assert [f.degree() for f in specialized] == [norms[key].shape[0]-1 for key in ('n2','n3','n4')]
    assert all(specialized[0].gcd(f) == ONE for f in specialized[1:])
    b = nmod_poly([0,1],5)
    for u,expected in ((2,((b-1)*(b-2))**2),(3,b**4)):
        n2,n3,n4 = (diagonal_fiber(norms[key],u) for key in ('n2','n3','n4'))
        assert n2.gcd(n3).gcd(n4) == expected

    def at(matrix, b, c):
        # Direct multivariate evaluation avoids applying the prime scalar to
        # a packed polynomial, which would implicitly set c=b^STRIDE.
        result = []
        bp = np.array([pow(b,i,5) for i in range(STRIDE)], dtype=np.int32)
        for row in matrix:
            values = []
            for p in row:
                co = np.fromiter(map(int,p.coeffs()), dtype=np.uint8)
                filled = np.zeros(((len(co)+STRIDE-1)//STRIDE)*STRIDE, dtype=np.int32)
                filled[:len(co)] = co
                polynomial = nmod_poly(list(map(int,(filled.reshape(-1,STRIDE)@bp)%5)),5)
                values.append(int(polynomial(c)))
            result.append(values)
        return result

    # The concatenated columns span the ideal of all sections tested in
    # this fiber algebra. The codimension gives the quotient length.
    for b,c,length,alternate_length in ((0,3,2,2),(1,1,1,1),(2,0,1,0)):
        rows = [at(matrices[key],b,c) for key in ('G2','G3','G4')]
        joint = [rows[0][i]+rows[1][i]+rows[2][i] for i in range(6)]
        rank = nmod_mat(joint,5).rank()
        assert 6-rank == length
        m_vertex = [[table[2,j][i] for j in range(6)] for i in range(6)]
        invertible_part = (nmod_mat(at(m_vertex,b,c),5)**6).tolist()
        assert nmod_mat([joint[i]+invertible_part[i] for i in range(6)],5).rank() == 6
        for key in ('dalt','dedge'):
            if key in matrices:
                extra = at(matrices[key],b,c)
                joint = [joint[i]+extra[i] for i in range(6)]
                if key == 'dalt':
                    assert 6-nmod_mat(joint,5).rank() == alternate_length
                elif 'dalt' in matrices:
                    assert nmod_mat(joint,5).rank() == 6


def projection_coefficients(sections, alternates):
    """Compute the three norms and the trace polynomials for each supplied test."""
    table = product_table()
    weights = {'G2':368, 'G3':376, 'G4':384}
    matrices = {key:multiplication_matrix(sections[key],table,w) for key,w in weights.items()}
    raw_norms = {key:determinant(matrix) for key,matrix in matrices.items()}
    norms = {'n'+key[1]:grid(value,6*weights[key]) for key,value in raw_norms.items()}
    assert [norms[key].shape for key in ('n2','n3','n4')] == [(733,1101),(746,1124),(769,1148)]
    c,b = np.nonzero(norms['n2'])
    assert np.max(2*b+3*c) == 2208
    identity = [[ONE if i == j else ZERO for j in range(6)] for i in range(6)]
    directions = [('d0',identity,0),('d3',matrices['G3'],376),('d4',matrices['G4'],384)]
    for key,section in alternates.items():
        matrices[key] = multiplication_matrix(section,table,400)
        directions.append((key,matrices[key],400))
    verify_base_cuts(norms, matrices, table)
    traces = {}
    for key,direction,weight in directions:
        base,trace = determinant_and_derivative(matrices['G2'],direction)
        assert base == raw_norms['G2']
        traces[key] = grid(trace,5*368+weight)
    changed = {k:shear(v) for k,v in {'n2':norms['n2'],**traces}.items()}
    assert changed['n2'].shape[0] == 1103 and changed['n2'][-1,0] == 1
    assert not np.any(changed['n2'][-1,1:])
    f = specialize_prime(changed['n2'],1)
    assert f.degree() == 1102 and f.gcd(f.derivative()) == ONE
    assert f.gcd(specialize_prime(changed['d0'],1)) == ONE
    # Verify the shear against direct evaluations at all 25 prime-field pairs.
    for key,poly in {'n2':norms['n2'],**traces}.items():
        original = [specialize_prime(poly,b) for b in range(5)]
        transformed = [specialize_prime(changed[key],u) for u in range(5)]
        assert all(original[b]((u-b)%5) == transformed[u](b) for b in range(5) for u in range(5))
    return norms,traces,changed


def specialization_field():
    _,_,add,mul,_ = extension_tables((3,0))
    field = Extension(8,add,mul)
    codes = np.arange(field.order, dtype=np.int32)
    conjugates = codes.copy()
    minimum = np.ones(field.order,dtype=bool)
    # Strict comparisons discard all shorter Frobenius orbits as well.
    for _ in range(7):
        conjugates = field.power(conjugates,5)
        minimum &= codes < conjugates
    return field,codes[minimum]


def specialization_batches(polynomials, field, bases, batch_size=160):
    """Yield u and four or more specialization arrays in ascending b degree."""
    grids = {key:np.asarray(p,dtype=np.float32) for key,p in polynomials.items()}
    width = max(p.shape[1] for p in grids.values())
    places = 5**np.arange(8,dtype=np.int32)
    assert 16*width < 2**24
    for start in range(0,len(bases),batch_size):
        values = bases[start:start+batch_size]
        exponents = np.arange(width,dtype=np.int64)[:,None] * field.log[values]
        powers = field.exp[exponents%(field.order-1)]
        digits = ((powers[:,:,None]//places)%5).astype(np.float32).reshape(width,-1)
        batch = {}
        for key,p in grids.items():
            # Each dot product is an integer at most 16*width, hence exact in float32.
            evaluated = (p@digits[:p.shape[1]]).astype(np.int32)%5
            packed = evaluated.reshape(len(p),len(values),8)@places
            batch[key] = np.ascontiguousarray(packed.T,dtype='<u4')
            if start == 0:
                for j in range(0,len(p),53):
                    code = 0
                    for coefficient in p[j,::-1]:
                        code = field.add(field.mul(code,values[0]),int(coefficient))
                    assert batch[key][0,j] == code
        yield values,batch


def prepare(directory, polynomials, count):
    field,bases = specialization_field()
    if not 0 < count <= len(bases):
        raise ValueError(f"orbit count must lie between one and {len(bases)}")
    bases = bases[:count]
    directory.mkdir(parents=True,exist_ok=True)
    np.save(directory/'ubases.npy',bases.astype('<u4'))
    arrays = {key:np.lib.format.open_memmap(directory/(key+'-values.npy'),mode='w+',
                                            dtype='<u4',shape=(count,len(p)))
              for key,p in polynomials.items()}
    offset = 0
    for values,batch in specialization_batches(polynomials,field,bases):
        for key,data in batch.items():
            arrays[key][offset:offset+len(values)] = data
        offset += len(values)
    assert offset == count
    for array in arrays.values():
        array.flush()


def main():
    if not __debug__:
        raise RuntimeError("the polynomial checks require Python assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sections",type=Path,help="reconstructed G2,G3,G4 section JSON")
    parser.add_argument("--alternate",type=Path,help="weight-400 H2 section JSON")
    parser.add_argument("--edge",type=Path,help="weight-400 E2 section JSON")
    parser.add_argument("--prepare",type=Path,help="write coefficient grids and native worker inputs")
    parser.add_argument("--orbit-count",type=int,default=20000)
    args = parser.parse_args()
    alternates = {}
    for path,source,target in ((args.alternate,'H2','dalt'),(args.edge,'E2','dedge')):
        if path:
            alternates[target] = json.loads(path.read_text())[source]
    norms,traces,changed = projection_coefficients(json.loads(args.sections.read_text()),alternates)
    for key,p in norms.items():
        print(f"{key}: bidegree {p.shape[1]-1,p.shape[0]-1}, {np.count_nonzero(p)} terms.")
    if args.alternate and args.edge:
        print("Verified the unit ideal at (b,c) = (0,3), (1,1), (2,0).")
    if args.prepare:
        args.prepare.mkdir(parents=True,exist_ok=True)
        for key,poly in {**norms,**traces}.items():
            np.save(args.prepare/(key+'.npy'),poly)
        for key,poly in changed.items():
            np.save(args.prepare/(key+'-shear.npy'),poly)
        prepare(args.prepare,changed,args.orbit_count)
        print(f"Wrote {args.orbit_count} degree-eight specializations.")


if __name__ == "__main__":
    main()
