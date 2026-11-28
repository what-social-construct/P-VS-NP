// Evaluate divided common-line resultants over F_(5^7). The default vertex
// face uses x0 x1 y0 y1 y2; --total-zero uses s x y z. These two evaluations
// append G2 G3 G4 to each row. The three --global-*-slices modes use rows
// b r s x y z grouped by b, and output indexed coefficient values on each
// b-slice for python/gct_collision_global_sections.py. Build with C++17.
#include <algorithm>
#include <array>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
using namespace std;

void require(bool condition, const char *message) {
  if (!condition)
    throw runtime_error(message);
}

struct ChartUnavailable : runtime_error {
  using runtime_error::runtime_error;
};

// Discrete logarithms in F_5[w]/(w^7+3w+3). Each input integer encodes the
// seven coefficients in base five, starting with the constant term.
constexpr int field_order = 78125, period = field_order - 1;
array<int, field_order> logarithm, powers, addition_log;
int reduce_exponent(int n) { return n >= period ? n - period : n; }
void initialize_field() {
  int a = 1;
  logarithm.fill(-1);
  for (int i = 0; i < period; i++) {
    require(logarithm[a] == -1, "field generator repeated early");
    logarithm[a] = i;
    powers[i] = a;
    // Multiply by w and reduce w^7 = 2w+2 in the packed basis.
    int high = a / (field_order / 5);
    a = (a % (field_order / 5)) * 5;
    a = 25 * (a / 25) + 5 * ((a / 5 + 2 * high) % 5) + (2 * high) % 5;
  }
  require(a == 1, "field generator has the wrong order");
  // addition_log[i] is the logarithm of (1+w^i), with -1 for zero.
  for (int i = 0; i < period; i++) {
    a = powers[i];
    addition_log[i] = logarithm[a - a % 5 + (a + 1) % 5];
  }
}

struct Field {
  int exponent;
  Field(int v = 0) : exponent(logarithm[(v % 5 + 5) % 5]) {}
  static Field from_log(int exponent) {
    Field f;
    f.exponent = exponent;
    return f;
  }
  static Field unpack(int u) { return from_log(logarithm.at(u)); }
  int pack() const { return exponent < 0 ? 0 : powers[exponent]; }
  explicit operator bool() const { return exponent >= 0; }
  bool operator==(Field y) const { return exponent == y.exponent; }
  Field operator-() const {
    return exponent < 0 ? *this
                        : from_log(reduce_exponent(exponent + period / 2));
  }
  Field operator+(Field y) const {
    if (exponent < 0)
      return y;
    if (y.exponent < 0)
      return *this;
    int d = y.exponent - exponent;
    if (d < 0)
      d += period;
    int z = addition_log[d];
    return z < 0 ? Field() : from_log(reduce_exponent(z + exponent));
  }
  Field operator-(Field y) const { return *this + (-y); }
  Field operator*(Field y) const {
    return exponent < 0 || y.exponent < 0
               ? Field()
               : from_log(reduce_exponent(exponent + y.exponent));
  }
  Field inv() const {
    require(exponent >= 0, "division by zero");
    return from_log(exponent == 0 ? 0 : period - exponent);
  }
  Field pow(unsigned int power) const {
    if (power == 0)
      return Field(1);
    if (exponent < 0)
      return Field();
    return from_log((static_cast<long long>(exponent) * power) % period);
  }
  void operator+=(Field y) { *this = *this + y; }
  void operator-=(Field y) { *this = *this - y; }
};

using Matrix = vector<vector<Field>>;
Matrix zero_matrix(int r, int c) { return Matrix(r, vector<Field>(c)); }
// Reduce the first n columns, applying all operations to the augmented part.
// For a square leading block the return value is its original determinant.
Field row_reduce(Matrix &a, int n, vector<int> *pivot_columns = nullptr) {
  int r = 0;
  Field det(1);
  for (int j = 0; j < n && r < (int)a.size(); j++) {
    int k = r;
    while (k < (int)a.size() && !a[k][j])
      ++k;
    if (k == (int)a.size())
      continue;
    if (k != r) {
      swap(a[r], a[k]);
      det = -det;
    }
    det = det * a[r][j];
    Field scale = a[r][j].inv();
    for (int i = j; i < (int)a[r].size(); i++)
      a[r][i] = a[r][i] * scale;
    for (int k2 = 0; k2 < (int)a.size(); k2++)
      if (k2 != r && a[k2][j]) {
        scale = a[k2][j];
        for (int i = j; i < (int)a[r].size(); i++)
          a[k2][i] -= scale * a[r][i];
      }
    if (pivot_columns)
      pivot_columns->push_back(j);
    ++r;
  }
  return r == n ? det : Field();
}
Field determinant(Matrix a) {
  int n = a.size();
  return row_reduce(a, n);
}

const array<pair<int, int>, 9> entries = {
    {{0, 1}, {0, 2}, {0, 3}, {1, 1}, {1, 2}, {1, 3}, {2, 2}, {2, 3}, {3, 3}}};
using Vector = vector<Field>;
using SymmetricMatrix = array<array<Field, 4>, 4>;
SymmetricMatrix lift_tangent(const Vector &u) {
  SymmetricMatrix a{};
  for (int k = 0; k < 9; k++) {
    auto [i, j] = entries[k];
    a[j][i] = a[i][j] = u[k];
    a[0][0] -= (i == j ? Field(1) : Field(2)) * u[k];
  }
  return a;
}

using Triple = array<Field, 3>;
// Linear and quadratic coefficients in the direction X of per(J+sB+tX).
pair<Triple, Triple> polar_values(const SymmetricMatrix &b,
                                  const SymmetricMatrix &x) {
  Field coeff[4][3]{};
  array<int, 4> perm = {0, 1, 2, 3};
  do {
    Field term[5][3]{};
    term[0][0] = 1;
    for (int i = 0; i < 4; ++i) {
      Field s = b[i][perm[i]], t = x[i][perm[i]];
      for (int a = i + 1; a >= 0; --a)
        for (int c = min(2, i + 1 - a); c >= 0; --c) {
          if (a)
            term[a][c] += s * term[a - 1][c];
          if (c)
            term[a][c] += t * term[a][c - 1];
        }
    }
    for (int j = 0; j < 3; j++) {
      coeff[j + 1][1] += term[j + 1][1];
      coeff[j][2] += term[j][2];
    }
  } while (next_permutation(perm.begin(), perm.end()));
  return {{coeff[1][1], coeff[2][1], coeff[3][1]},
          {coeff[0][2], coeff[1][2], coeff[2][2]}};
}

using QuadraticForms = array<Matrix, 3>;

struct SectionData {
  Vector kernel;
  Vector auxiliary;
  Vector hyperplane;
};

Vector corrected_kernel(const array<Field, 6> &edges) {
  const auto [e01, e02, e03, e12, e13, e23] = edges;
  Field total = e01 + e02 + e03 + e12 + e13 + e23;
  return {e01,
          e02,
          e03,
          Field(3) * total - Field(2) * (e01 + e12 + e13),
          e12,
          e13,
          Field(3) * total - Field(2) * (e02 + e12 + e23),
          e23,
          Field(3) * total - Field(2) * (e03 + e13 + e23)};
}

SectionData vertex_face(const array<Field, 5> &coordinates) {
  auto [x0, x1, y0, y1, y2] = coordinates;
  require(y0 + y1 + y2 == Field(1), "sample must have y0+y1+y2=1");
  // In the tangent entry-sum hyperplane D=X00+X11+X33 equals -2T-X22.
  Vector d{-2, -2, -2, 0, -2, -2, -1, -2, 0};
  Vector h{0, 1, 0, 0, 1, 0, 0, 1, 0};
  return {corrected_kernel({y2, x0, y1, x1, y0, -x0 - x1}), d, h};
}

SectionData total_zero_face(Field s, Field x, Field y, Field z,
                            int auxiliary_slot) {
  Field t = Field(-1) - s;
  auto kernel = corrected_kernel(
      {Field(1) + x, s + y, t + z, t - z, s - y, Field(1) - x});
  Vector d(9);
  d[auxiliary_slot] = 1;
  // r=(X01+X23)/2 and r(B)=1. Subtracting the slot at B times r kills B.
  d[0] -= Field(3) * kernel[auxiliary_slot];
  d[7] -= Field(3) * kernel[auxiliary_slot];
  Vector h{1, 1, 1, 0, 1, 1, 0, 1, 0};
  return {kernel, d, h};
}

// Select a frame in which D,H are the last two coordinates of W. The returned
// scalar converts its volume to the fixed determinant line of the ambient
// tangent space.
void compute_frame(const SectionData &sample, QuadraticForms &grams,
                   Field &volume, int offset) {
  const Vector &b = sample.kernel;
  SymmetricMatrix B = lift_tangent(b);
  Matrix m = zero_matrix(9, 18);
  for (int i = 0; i < 9; i++) {
    Vector unit(9);
    unit[i] = 1;
    SymmetricMatrix direction = lift_tangent(unit);
    auto linear = polar_values(B, direction).first;
    for (int j = 0; j < 3; j++)
      m[j][i] = linear[j];
    m[7][i] = sample.auxiliary[i];
    m[8][i] = sample.hyperplane[i];
    m[i][9 + i] = 1;
  }
  // B belongs to the polar kernel and to the kernels of D and H.
  for (int r : {0, 1, 2, 7, 8}) {
    Field value;
    for (int i = 0; i < 9; ++i)
      value += m[r][i] * b[i];
    require(!value, "sample direction lies outside the required polar kernel");
  }
  // The first three inverse columns lift the polar quotient. Replacing its
  // fourth inverse column by B multiplies the basis determinant by gauge(B).
  // The last five inverse columns then give a frame for ker(polars)/<B>.
  int gauge = offset;
  while (!b[gauge])
    gauge = (gauge + 1) % 9;
  m[3][gauge] = 1;
  for (int i = 0; i < 9; i++)
    for (int j = i + 1; j < 9; j++)
      for (int k = j + 1; k < 9; k++) {
        Matrix a = m;
        a[4][(i + offset) % 9] = 1;
        a[5][(j + offset) % 9] = 1;
        a[6][(k + offset) % 9] = 1;
        Field frame_determinant = row_reduce(a, 9);
        if (!frame_determinant)
          continue;
        volume = frame_determinant * b[gauge].inv();
        vector<Vector> frame(5, Vector(9));
        array<Triple, 5> diagonal_values{};
        for (int r = 0; r < 5; r++) {
          for (int c = 0; c < 9; c++)
            frame[r][c] = a[c][9 + 4 + r];
          diagonal_values[r] = polar_values(B, lift_tangent(frame[r])).second;
        }
        for (auto &q : grams)
          q = zero_matrix(5, 5);
        for (int r = 0; r < 5; r++)
          for (int j = 0; j < 3; j++)
            grams[j][r][r] = diagonal_values[r][j];
        for (int r = 0; r < 5; r++)
          for (int t = r + 1; t < 5; t++) {
            Vector v = frame[r];
            for (int c = 0; c < 9; c++)
              v[c] += frame[t][c];
            auto cross = polar_values(B, lift_tangent(v)).second;
            for (int j = 0; j < 3; j++)
              grams[j][r][t] = grams[j][t][r] =
                  Field(3) *
                  (cross[j] - diagonal_values[r][j] - diagonal_values[t][j]);
          }
        return;
      }
  throw ChartUnavailable(
      "D,H do not extend to a frame of the corrected kernel");
}

// In the affine chart H=0, D=1 the three affine coordinates have 35
// monomials up to degree four. The leading 15 are the degree-four monomials.
using Monomial = array<int, 3>;
vector<Monomial> monomials;
int monomial_indices[5][5][5];
int index_of(const Monomial &p) { return monomial_indices[p[0]][p[1]][p[2]]; }
Monomial multiply_monomials(Monomial p, const Monomial &q) {
  for (int j = 0; j < 3; j++)
    p[j] += q[j];
  return p;
}
int degree(Monomial p) { return p[0] + p[1] + p[2]; }
void initialize_monomials() {
  for (int d = 4; d >= 0; --d)
    for (int x = d; x >= 0; --x)
      for (int y = d - x; y >= 0; --y) {
        Monomial m = {x, y, d - x - y};
        monomial_indices[x][y][m[2]] = monomials.size();
        monomials.push_back(m);
      }
}

using AffineQuadrics = array<Vector, 3>;
// Macaulay's degree-four determinant for three homogeneous ternary quadrics.
// Rows/columns divisible by two distinct squares form the extraneous minor.
Field resultant_at_infinity(const AffineQuadrics &q) {
  Matrix a = zero_matrix(15, 15);
  vector<int> mixed;
  for (int i = 0; i < 15; i++) {
    Monomial p = monomials[i];
    int k = 0;
    while (p[k] < 2)
      ++k;
    if (count_if(p.begin(), p.end(), [](int a) { return a >= 2; }) > 1)
      mixed.push_back(i);
    p[k] -= 2;
    for (int j = 0; j < 35; j++)
      if (degree(monomials[j]) == 2)
        a[i][index_of(multiply_monomials(p, monomials[j]))] = q[k][j];
  }
  Matrix extra = zero_matrix(mixed.size(), mixed.size());
  for (int i = 0; i < (int)mixed.size(); i++)
    for (int j = 0; j < (int)mixed.size(); j++)
      extra[i][j] = a[mixed[i]][mixed[j]];
  Field d = determinant(extra);
  if (!d)
    throw ChartUnavailable(
        "Macaulay formula has a zero denominator in this frame");
  return determinant(a) * d.inv();
}

using Operator = array<array<Field, 8>, 8>;
Operator compose(const Operator &a, const Operator &b) {
  Operator c{};
  for (int i = 0; i < 8; i++)
    for (int j = 0; j < 8; j++)
      for (int k = 0; k < 8; k++)
        c[i][j] += a[i][k] * b[k][j];
  return c;
}
void add_scaled(Operator &a, const Operator &b, Field s) {
  if (s)
    for (int i = 0; i < 8; i++)
      for (int j = 0; j < 8; j++)
        a[i][j] += s * b[i][j];
}

// Construct multiplication by each of the five coordinates on H=0,D=1.
array<Operator, 5> position_operators(const AffineQuadrics &q) {
  // Row-reduce all monomial multiples of the three quadrics through degree
  // four. The nonpivot columns form the basis of the affine intersection
  // algebra.
  Matrix rows;
  for (int k = 0; k < 3; k++)
    for (auto &m : monomials)
      if (degree(m) <= 2) {
        Vector row(35);
        for (int j = 0; j < 35; j++)
          if (q[k][j])
            row[index_of(multiply_monomials(m, monomials[j]))] = q[k][j];
        rows.push_back(row);
      }
  vector<int> pivot_columns;
  row_reduce(rows, 35, &pivot_columns);
  require(pivot_columns.size() == 27,
          "quadratic section does not have quotient dimension eight in degree "
          "four");
  vector<int> basis_columns;
  for (int j = 0; j < 35; j++)
    if (!binary_search(pivot_columns.begin(), pivot_columns.end(), j))
      basis_columns.push_back(j);
  array<Operator, 5> positions{};
  for (int i = 0; i < 8; i++) {
    positions[3][i][i] = 1;
    for (int k = 0; k < 3; k++) {
      Monomial m = monomials[basis_columns[i]];
      require(degree(m) < 4, "basis monomial degree exceeds three");
      m[k]++;
      int p = index_of(m);
      auto it = find(basis_columns.begin(), basis_columns.end(), p);
      if (it != basis_columns.end())
        positions[k][i][it - basis_columns.begin()] = 1;
      else {
        int at = lower_bound(pivot_columns.begin(), pivot_columns.end(), p) -
                 pivot_columns.begin();
        require(at < static_cast<int>(pivot_columns.size()) &&
                    pivot_columns[at] == p,
                "monomial has no reduction");
        for (int j = 0; j < 8; j++)
          positions[k][i][j] = -rows[at][basis_columns[j]];
      }
    }
  }
  return positions;
}

Triple evaluate(const SectionData &sample, int offset) {
  QuadraticForms grams;
  Field volume;
  compute_frame(sample, grams, volume, offset);
  AffineQuadrics q;
  for (auto &v : q)
    v.resize(35);
  for (int k = 0; k < 3; k++)
    for (int i = 0; i < 4; i++)
      for (int j = 0; j < 4; j++) {
        Monomial m{};
        if (i < 3)
          m[i]++;
        if (j < 3)
          m[j]++;
        q[k][index_of(m)] += grams[k][i][j];
      }
  Field boundary_resultant = resultant_at_infinity(q);
  if (!boundary_resultant)
    throw ChartUnavailable("section has a point at infinity in D=1");
  auto positions = position_operators(q);
  // The five position operators represent (z0,z1,z2,1,0). Use them to
  // evaluate the three bilinear polar rows in the eight-dimensional algebra.
  Operator polar[3][5]{};
  for (int k = 0; k < 3; k++)
    for (int j = 0; j < 5; j++)
      for (int i = 0; i < 4; i++)
        add_scaled(polar[k][j], positions[i], grams[k][i][j]);
  // D is the fourth coordinate. Expanding the cofactors along that row
  // leaves the three-by-three minors on the four indicated columns.
  const array<int, 4> cofactor_columns = {0, 1, 2, 4};
  array<Operator, 5> cofactor{};
  for (int omit = 0; omit < 4; omit++) {
    array<int, 3> cols{};
    int l = 0;
    for (int j = 0; j < 4; j++)
      if (j != omit)
        cols[l++] = cofactor_columns[j];
    do {
      auto [a, b, c] = cols;
      int inversions = (a > b) + (a > c) + (b > c) + omit;
      add_scaled(cofactor[cofactor_columns[omit]],
                 compose(compose(polar[0][a], polar[1][b]), polar[2][c]),
                 Field(inversions % 2 ? -1 : 1));
    } while (next_permutation(cols.begin(), cols.end()));
  }
  array<Operator, 3> sextics{};
  for (int i : cofactor_columns)
    for (int j : cofactor_columns)
      if (i <= j) {
        auto v = compose(cofactor[i], cofactor[j]);
        for (int k = 0; k < 3; k++)
          add_scaled(sextics[k], v, grams[k][i][j] * Field(i == j ? 1 : 2));
      }
  // Poisson gives B_D^6 times the norm of the sextic. The divided
  // resultant removes B_D^2. A frame change contributes its volume to
  // the power 48 when the result is expressed in the fixed ambient volume.
  Field scale = volume.pow(48) * boundary_resultant.pow(4);
  Triple result;
  for (int k = 0; k < 3; k++) {
    Matrix a = zero_matrix(8, 8);
    for (int i = 0; i < 8; i++)
      copy(sextics[k][i].begin(), sextics[k][i].end(), a[i].begin());
    result[k] = scale * determinant(a);
  }
  return result;
}

Triple vertex_resultants(const vector<Field> &coordinates) {
  // Relabel the three incident/opposite edge pairs and verify every
  // section value in two frames for each labeling. Offsets 0 and 5
  // start the gauge search at the nonzero edges y2 and y0.
  array<Field, 3> x{coordinates[0], coordinates[1],
                    -coordinates[0] - coordinates[1]};
  array<Field, 3> y{coordinates[2], coordinates[3], coordinates[4]};
  const array<int, 3> identity{0, 1, 2};
  auto permutation = identity;
  Triple result;
  do {
    auto [a, b, c] = permutation;
    const array<Field, 5> relabeled{x[a], x[b], y[a], y[b], y[c]};
    const auto value = evaluate(vertex_face(relabeled), 0);
    require(value == evaluate(vertex_face(relabeled), 5),
            "resultants disagree between the two frames");
    if (permutation == identity)
      result = value;
    else
      require(result == value, "resultants disagree between edge permutations");
  } while (next_permutation(permutation.begin(), permutation.end()));
  return result;
}

Triple total_zero_resultants(const vector<Field> &coordinates) {
  Field s = coordinates[0], x = coordinates[1], y = coordinates[2],
        z = coordinates[3];
  Triple result = evaluate(total_zero_face(s, x, y, z, 1), 5);
  // The Klein four group changes two signs at a time. Recompute after each
  // relabeling and use a second auxiliary covector in a different frame.
  for (int flip_x : {1, -1})
    for (int flip_y : {1, -1}) {
      Field a = Field(flip_x) * x, b = Field(flip_y) * y,
            c = Field(flip_x * flip_y) * z;
      require(result == evaluate(total_zero_face(s, a, b, c, 2), 0) &&
                  result == evaluate(total_zero_face(s, a, b, c, 1), 5),
              "total-zero section values disagree between labelings or frames");
    }
  return result;
}

constexpr array<int, 6> basis_weights{0, 3, 4, 5, 6, 9};
enum class Hyperplane { vertex, squared_vertex, edge };
struct SliceTest {
  Hyperplane hyperplane;
  vector<int> weights;
  int columns;
};

Vector packed_row(const string &line, int width) {
  istringstream input(line);
  Vector values;
  for (int i = 0; i < width; ++i) {
    int value;
    require(static_cast<bool>(input >> value), "missing packed field element");
    require(value >= 0 && value < field_order,
            "packed value outside [0,78124]");
    values.push_back(Field::unpack(value));
  }
  string extra;
  require(!(input >> extra), "unexpected trailing input");
  return values;
}

Triple global_resultants(const Vector &kernel,
                         const array<Field, 4> &vertex_sums,
                         Hyperplane hyperplane) {
  const Vector total{1, 1, 1, 0, 1, 1, 0, 1, 0};
  Vector h(9);
  if (hyperplane == Hyperplane::edge) {
    Field squares;
    for (int i = 0; i < 9; ++i)
      squares += total[i] * kernel[i] * kernel[i];
    for (int i = 0; i < 9; ++i)
      h[i] = total[i] * (Field(2) * kernel[i] - squares);
  } else {
    for (int j = 0; j < 9; ++j) {
      Vector unit(9);
      unit[j] = 1;
      auto direction = lift_tangent(unit);
      for (int v = 0; v < 4; ++v) {
        // z_v(X)=X_vv - T(X)/2 + 2m_v(X) and H_B(X)=sum_v m_v(B)^p z_v(X).
        Field corrected = direction[v][v] - Field(3) * total[j];
        for (int k = 0; k < 4; ++k)
          if (k != v)
            corrected += Field(2) * direction[v][k];
        h[j] += (hyperplane == Hyperplane::vertex
                     ? vertex_sums[v]
                     : vertex_sums[v] * vertex_sums[v]) *
                corrected;
      }
    }
  }
  Triple first;
  int found = 0;
  for (int slot = 0; slot < 9; ++slot) {
    Vector d(9);
    d[slot] = 1;
    for (int i = 0; i < 9; ++i)
      d[i] -= Field(3) * kernel[slot] * total[i]; // T(B)=2
    try {
      Triple result = evaluate({kernel, d, h}, found == 0 ? 0 : 5);
      if (found == 0) {
        first = result;
        ++found;
      } else {
        require(result == first,
                "global section values disagree in two frames");
        return first;
      }
    } catch (const ChartUnavailable &) {
      // This auxiliary form or this determinant chart missed the section.
    }
  }
  throw runtime_error("global sample lacks two usable auxiliary frames");
}

Vector global_interpolation_row(const Vector &sample, const SliceTest &test) {
  Field b = sample[0], r = sample[1], s = sample[2], t = Field(1) - r - s;
  Field x = sample[3], y = sample[4], z = sample[5];
  require(r * s + r * t + s * t == b,
          "sample lies above another second elementary coefficient");
  Vector kernel = corrected_kernel({r + x, s + y, t + z, t - z, s - y, r - x});
  auto B = lift_tangent(kernel);
  array<Field, 4> sums{};
  for (int i = 0; i < 4; ++i)
    for (int j = 0; j < 4; ++j)
      if (i != j)
        sums[i] += B[i][j];
  Field X = x * x, Y = y * y, Z = z * z;
  Field m = X + Y + Z - r * X - s * Y - t * Z;
  Field M = sums[0] * sums[1] * sums[2] * sums[3];
  Field o = r * Y * Z + s * X * Z + t * X * Y;
  array<Field, 6> basis{Field(1), m, M, o, m * m, M * o};
  Field c = r * s * t;
  Vector row;
  for (int i = 0; i < 6; ++i) {
    Field value = basis[i];
    for (int j = 0; 3 * j + basis_weights[i] <= test.weights.back(); ++j) {
      row.push_back(value);
      value = value * c;
    }
  }
  auto result = global_resultants(kernel, sums, test.hyperplane);
  row.insert(row.end(), result.begin(), result.begin() + test.weights.size());
  return row;
}

void write_global_slice(Field base, Matrix &rows, const SliceTest &test) {
  int width = test.columns;
  int augmented_width = width + static_cast<int>(test.weights.size());
  require(static_cast<int>(rows.size()) >= width &&
              static_cast<int>(rows.front().size()) == augmented_width,
          "incomplete b-slice");
  vector<int> pivots;
  row_reduce(rows, augmented_width, &pivots);
  require(static_cast<int>(pivots.size()) == width,
          "inconsistent or rank-deficient b-slice");
  for (int j = 0; j < width; ++j)
    require(pivots[j] == j, "the section columns are not independent");
  int row = 0;
  for (int i = 0; i < 6; ++i)
    for (int j = 0; 3 * j + basis_weights[i] <= test.weights.back(); ++j) {
      cout << base.pack() << ' ' << i << ' ' << j;
      for (size_t k = 0; k < test.weights.size(); ++k) {
        auto coefficient = rows[row][width + k];
        require(!coefficient || 3 * j + basis_weights[i] <= test.weights[k],
                "slice coefficient exceeds section weight");
        cout << ' ' << coefficient.pack();
      }
      cout << '\n';
      ++row;
    }
}

int replay_global_slices(const SliceTest &test) {
  initialize_field();
  initialize_monomials();
  string line;
  Matrix rows;
  int base = -1, count = 0, slices = 0;
  while (getline(cin, line)) {
    ++count;
    try {
      auto values = packed_row(line, 6);
      int next = values[0].pack();
      if (next != base) {
        if (!rows.empty()) {
          write_global_slice(Field::unpack(base), rows, test);
          rows.clear();
        }
        require(next > base, "expected increasing contiguous b-slices");
        base = next;
        ++slices;
      }
      rows.push_back(global_interpolation_row(values, test));
    } catch (const exception &error) {
      throw runtime_error("sample " + to_string(count) + ": " + error.what());
    }
  }
  require(cin.eof() && !rows.empty(), "expected global samples");
  write_global_slice(Field::unpack(base), rows, test);
  cout.flush();
  require(static_cast<bool>(cout), "could not write global slices");
  cerr << count << " samples; " << slices << " slices of rank " << test.columns
       << "\n";
  return 0;
}

int replay(bool total_zero) {
  initialize_field();
  initialize_monomials();
  string line;
  int count = 0;
  while (getline(cin, line)) {
    ++count;
    try {
      auto coordinates = packed_row(line, total_zero ? 4 : 5);
      Triple result = total_zero ? total_zero_resultants(coordinates)
                                 : vertex_resultants(coordinates);
      for (auto value : coordinates)
        cout << value.pack() << ' ';
      cout << result[0].pack() << ' ' << result[1].pack() << ' '
           << result[2].pack() << '\n';
    } catch (const exception &err) {
      throw runtime_error("sample " + to_string(count) + ": " + err.what());
    }
  }
  require(cin.eof(), "failed to read input");
  require(count > 0, "expected at least one sample");
  cout.flush();
  require(static_cast<bool>(cout), "could not write results");
  cerr << count << " evaluations\n";
  return 0;
}
} // namespace

int main(int argc, char **argv) {
  try {
    if (argc == 2 && std::string(argv[1]) == "--global-slices")
      return replay_global_slices({Hyperplane::vertex, {368, 376, 384}, 764});
    if (argc == 2 && std::string(argv[1]) == "--global-squared-slices")
      return replay_global_slices({Hyperplane::squared_vertex, {400}, 795});
    if (argc == 2 && std::string(argv[1]) == "--global-edge-slices")
      return replay_global_slices({Hyperplane::edge, {400}, 795});
    bool total_zero = argc == 2 && std::string(argv[1]) == "--total-zero";
    require(argc == 1 || total_zero, "usage: gct_common_line_resultants "
                                     "[--total-zero|--global-slices|--global-"
                                     "squared-slices|--global-edge-slices]");
    return replay(total_zero);
  } catch (const std::exception &error) {
    std::cerr << error.what() << '\n';
    return 1;
  }
}
