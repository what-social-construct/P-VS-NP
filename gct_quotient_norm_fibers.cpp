// Compute the intrinsic norms on the fibers u=c+b over the degree-eight field.
// Build with C++17. Input arrays are produced by gct_collision_global_norms.py.
#include <algorithm>
#include <array>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <regex>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using std::string;
using std::vector;
namespace fs = std::filesystem;
constexpr int field_size = 390625;
constexpr int period = field_size - 1;
constexpr int zero = -1;
vector<int> logarithm(field_size, zero), powers(period), log_one_minus(period);

void require(bool condition, const string &message) {
  if (!condition)
    throw std::runtime_error(message);
}

int reduce(int exponent) {
  return exponent >= period ? exponent - period : exponent;
}

void initialize_field() {
  // w^8 + w^4 + 3w^2 + 4w + 2, with base-five digits in ascending order.
  const std::array<int, 5> modulus{2, 4, 3, 0, 1};
  int a = 1;
  for (int i = 0; i < period; ++i) {
    require(a && logarithm[a] == zero, "the specified w is not primitive");
    logarithm[a] = i;
    powers[i] = a;
    int top = a / (field_size / 5);
    a = (a % (field_size / 5)) * 5;
    int place = 1;
    for (int coefficient : modulus) {
      int digit = a / place % 5;
      a += place * ((digit + 20 - top * coefficient) % 5 - digit);
      place *= 5;
    }
  }
  require(a == 1, "incorrect field period");
  for (int i = 0; i < period; ++i) {
    int minus = 0;
    for (int place = 1; place < field_size; place *= 5)
      minus += place * ((5 - powers[i] / place % 5) % 5);
    log_one_minus[i] = logarithm[minus - minus % 5 + (minus + 1) % 5];
  }
}

int multiply(int a, int b) {
  return a == zero || b == zero ? zero : reduce(a + b);
}

int subtract(int a, int b) {
  if (b == zero)
    return a;
  if (a == zero)
    return reduce(b + period / 2);
  int difference = b - a;
  if (difference < 0)
    difference += period;
  int adjust = log_one_minus[difference];
  return adjust == zero ? zero : reduce(a + adjust);
}

int degree(const vector<int> &polynomial, int maximum) {
  while (maximum >= 0 && polynomial[maximum] == zero)
    --maximum;
  return maximum;
}

// Euclidean resultant in logarithm coordinates. For m=deg A, n=deg B,
// r=deg(A mod B), the update factor is (-1)^(mn) lc(B)^(m-r).
int resultant(vector<int> a, vector<int> b) {
  int m = degree(a, int(a.size()) - 1), n = degree(b, int(b.size()) - 1);
  if (m < 0 || n < 0)
    return zero;
  std::int64_t exponent = 0;
  while (n > 0) {
    int leading = b[n];
    for (int i = m; i >= n; --i) {
      if (a[i] == zero)
        continue;
      int scale = a[i] - leading;
      if (scale < 0)
        scale += period;
      for (int j = 0; j < n; ++j) {
        int &entry = a[i - n + j];
        entry = subtract(entry, multiply(scale, b[j]));
      }
    }
    int remainder_degree = degree(a, std::min(m, n - 1));
    if (remainder_degree < 0)
      return zero;
    exponent += std::int64_t(m - remainder_degree) * leading;
    if ((m & n & 1) != 0)
      exponent += period / 2;
    a.swap(b);
    m = n;
    n = remainder_degree;
  }
  return (exponent + std::int64_t(m) * b[0]) % period;
}

// The replay uses uncompressed, row-major, little-endian uint32 NumPy arrays.
class Rows {
  std::ifstream input;
  vector<std::uint32_t> packed;

public:
  std::size_t count;
  explicit Rows(const fs::path &file) : input(file, std::ios::binary) {
    char magic[6];
    input.read(magic, 6);
    require(input && string(magic, 6) == "\x93NUMPY",
            "invalid NumPy file: " + file.string());
    int version = input.get();
    input.get(); // minor version
    require(version == 1 || version == 2, "unsupported NumPy header version");
    unsigned header_size = 0;
    for (int i = 0; i < (version == 1 ? 2 : 4); ++i) {
      int digit = input.get();
      require(digit >= 0, "truncated NumPy header");
      header_size |= unsigned(digit) << (8 * i);
    }
    require(header_size <= 65536, "oversized NumPy header");
    string header(header_size, ' ');
    input.read(header.data(), header.size());
    require(input && header.find("'<u4'") != string::npos &&
                header.find("'fortran_order': False") != string::npos,
            "expected row-major <u4 data");
    std::smatch shape;
    const std::regex pattern(R"('shape':\s*\(\s*([0-9]+)\s*,\s*([0-9]*)\s*\))");
    require(std::regex_search(header, shape, pattern),
            "expected a vector or matrix");
    count = std::stoul(shape[1]);
    packed.resize(shape[2].length() ? std::stoul(shape[2]) : 1);
    require(count && !packed.empty(), "empty input array");
  }
  vector<int> next() {
    input.read(reinterpret_cast<char *>(packed.data()),
               packed.size() * sizeof(packed[0]));
    require(bool(input), "truncated NumPy data");
    vector<int> logs(packed.size());
    for (std::size_t j = 0; j < packed.size(); ++j)
      logs[j] = logarithm.at(packed[j]);
    return logs;
  }
};

void run(const fs::path &directory, const vector<string> &projections) {
  const std::uint32_t endian_test = 1;
  require(*reinterpret_cast<const unsigned char *>(&endian_test) == 1,
          "little-endian host required");
  initialize_field();
  Rows bases(directory / "ubases.npy"), norms(directory / "n2-values.npy"),
      trace(directory / "d0-values.npy");
  vector<Rows> derivative;
  for (const string &name : projections)
    derivative.emplace_back(directory / (name + "-values.npy"));
  require(norms.count == bases.count && trace.count == bases.count,
          "inconsistent row counts");
  for (const Rows &rows : derivative)
    require(rows.count == bases.count, "inconsistent derivative row count");
  std::size_t accepted = 0;
  for (std::size_t i = 0; i < bases.count; ++i) {
    auto u = bases.next(), n = norms.next();
    require(u.size() == 1 && n.size() == 1103 && n.back() == 0,
            "expected monic degree-1102 norm");
    int denominator = resultant(n, trace.next());
    vector<int> values;
    for (Rows &rows : derivative) {
      auto polynomial = rows.next();
      if (denominator != zero) {
        int numerator = resultant(n, polynomial);
        values.push_back(
            numerator == zero
                ? 0
                : powers[reduce(numerator + period - denominator)]);
      }
    }
    if (denominator == zero)
      continue;
    std::cout << (u[0] == zero ? 0 : powers[u[0]]);
    for (int v : values)
      std::cout << ' ' << v;
    std::cout << '\n';
    ++accepted;
  }
  require(accepted && bool(std::cout), "no usable output");
  std::cerr << accepted << " usable fibers out of " << bases.count << '\n';
}
} // namespace

int main(int argc, char **argv) {
  if (argc < 3) {
    std::cerr
        << "Usage: gct_quotient_norm_fibers ARRAY_DIRECTORY d3 d4 [dalt ...]\n";
    return 1;
  }
  try {
    run(argv[1], vector<string>(argv + 2, argv + argc));
  } catch (const std::exception &error) {
    std::cerr << error.what() << '\n';
    return 1;
  }
}
