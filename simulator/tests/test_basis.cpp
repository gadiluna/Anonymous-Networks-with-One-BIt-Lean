#include "../exact_basis.hpp"

#include <cstdlib>
#include <iostream>
#include <random>
#include <string>

using Matrix = std::vector<std::vector<mpq_class>>;

static void require(bool condition, const std::string& what) {
  if (!condition) throw std::runtime_error(what);
}

// Independent, deliberately simple full rational Gaussian elimination oracle.
// It shares neither the integer elimination nor the back-substitution code.
static std::pair<Matrix, std::vector<std::size_t>> rref(Matrix a, std::size_t m) {
  std::vector<std::size_t> pivots;
  std::size_t r = 0;
  for (std::size_t j = 0; j < m && r < a.size(); ++j) {
    std::size_t p = r;
    while (p < a.size() && a[p][j] == 0) ++p;
    if (p == a.size()) continue;
    std::swap(a[r], a[p]);
    const mpq_class divisor = a[r][j];
    for (auto& x : a[r]) x /= divisor;
    for (std::size_t k = 0; k < a.size(); ++k) {
      if (k == r || a[k][j] == 0) continue;
      const mpq_class factor = a[k][j];
      for (std::size_t l = 0; l < m; ++l) a[k][l] -= factor * a[r][l];
    }
    pivots.push_back(j);
    ++r;
  }
  a.resize(r);
  return {std::move(a), std::move(pivots)};
}

static void check(const onebit::ExactBasis& basis, const Matrix& rows) {
  auto reduced = rref(rows, basis.width());
  require(basis.rank() == reduced.second.size(), "rank differs from independent RREF");
  if (basis.rank() == basis.width()) {
    bool threw = false;
    try { (void)basis.witness(); } catch (const std::domain_error&) { threw = true; }
    require(threw, "full rank witness was accepted");
    return;
  }
  std::size_t free = 0;
  for (auto p : reduced.second) {
    if (p != free) break;
    ++free;
  }
  std::vector<mpq_class> expected(basis.width());
  expected[free] = 1;
  for (std::size_t k = 0; k < reduced.second.size(); ++k)
    expected[reduced.second[k]] = -reduced.first[k][free];
  const auto actual = basis.witness();
  require(actual == expected, "canonical least-free witness differs from independent RREF");
  for (const auto& row : rows) {
    mpq_class dot = 0;
    for (std::size_t j = 0; j < row.size(); ++j) dot += row[j] * actual[j];
    require(dot == 0, "witness does not annihilate original row");
  }
  mpq_class sum = 0;
  for (const auto& x : expected) sum += x;
  if (sum != 0) {
    for (auto& x : expected) x /= sum;
    require(basis.normalized() == expected, "normalized witness mismatch");
  } else {
    bool threw = false;
    try { (void)basis.normalized(); } catch (const std::domain_error&) { threw = true; }
    require(threw, "zero-sum normalization was accepted");
  }
}

int main() {
  try {
    std::mt19937_64 random(0x9561eada497buLL);
    std::size_t append_attempts = 0, dependent_rows = 0, refinements = 0;
    for (std::size_t trial = 0; trial < 2500; ++trial) {
      const std::size_t m = 1 + random() % 10;
      onebit::ExactBasis basis(m);
      Matrix rows;
      check(basis, rows);
      for (std::size_t iteration = 0; iteration < 20; ++iteration) {
        if (iteration % 5 == 4 && basis.width() < 16) {
          const std::size_t old = basis.width();
          std::vector<std::size_t> parent(old + 1 + random() % 3);
          for (std::size_t j = 0; j < old; ++j) parent[j] = j;
          for (std::size_t j = old; j < parent.size(); ++j) parent[j] = random() % old;
          basis.lift(parent);
          for (auto& row : rows)
            for (std::size_t j = old; j < parent.size(); ++j)
              row.push_back(row[parent[j]]);
          ++refinements;
          check(basis, rows);
        }
        std::vector<long> row(basis.width());
        for (auto& x : row) {
          // Mix dense and sparse rows; include zeros and nonprimitive content.
          x = static_cast<long>(random() % 13) - 6;
          if (trial % 3 == 0 && random() % 4 != 0) x = 0;
          if (trial % 5 == 0) x *= 42;
        }
        if (iteration % 7 == 0 && !rows.empty())
          for (std::size_t j = 0; j < row.size(); ++j)
            row[j] = 3 * rows[random() % rows.size()][j].get_num().get_si();
        // Explicit all-zero and exact duplicate cases, distinct from random
        // dependence.  Original inputs remain integral after every refinement.
        if (iteration == 2) std::fill(row.begin(), row.end(), 0);
        if (iteration == 3 && !rows.empty())
          for (std::size_t j = 0; j < row.size(); ++j)
            row[j] = rows.front()[j].get_num().get_si();
        Matrix extended = rows;
        extended.emplace_back(row.begin(), row.end());
        const bool independent = rref(extended, basis.width()).second.size() > basis.rank();
        bool accepted = true;
        try { basis.append(row); } catch (const std::domain_error&) { accepted = false; }
        require(accepted == independent, "independence decision differs from RREF");
        if (accepted) rows = std::move(extended);
        else ++dependent_rows;
        ++append_attempts;
        check(basis, rows);
      }
    }
    // Insert pivots out of order: eliminating a later pivot must scale entries
    // before that pivot too.  This catches a subtle incremental-echelon bug.
    {
      onebit::ExactBasis basis(4);
      Matrix rows;
      for (const std::vector<long>& row : std::vector<std::vector<long>>{
               {0, 0, 6, 9}, {4, 0, 5, 3}, {3, 7, 2, 8}}) {
        basis.append(row);
        rows.emplace_back(row.begin(), row.end());
        check(basis, rows);
      }
    }
    // Positive mass nullspace, including a refinement that splits one class.
    {
      onebit::ExactBasis basis(3);
      basis.append({3, -2, 0});
      require(basis.annihilates({2, 3, 5}), "initial mass invariant");
      basis.lift({0, 1, 2, 1});
      require(basis.annihilates({2, 1, 5, 2}), "refined mass invariant");
      basis.append({5, 0, -2, 0});
      basis.append({1, -2, 0, 0});
      const std::vector<mpq_class> expected = {mpq_class(1, 5), mpq_class(1, 10),
                                             mpq_class(1, 2), mpq_class(1, 5)};
      require(basis.normalized() == expected, "positive mass final normalization");
      require(!basis.annihilates({1, 1, 1, 1}), "false mass invariant accepted");
      bool threw = false;
      try { basis.lift({1, 0, 2, 3}); } catch (const std::invalid_argument&) { threw = true; }
      require(threw, "nonidentity old parent map accepted");
    }
    // Dense inputs force coefficients far past machine-word precision.
    {
      onebit::ExactBasis basis(40);
      Matrix rows;
      for (std::size_t k = 0; k < 39; ++k) {
        std::vector<long> row(40);
        for (auto& x : row) x = static_cast<long>(random() % 2000000001) - 1000000000;
        basis.append(row);
        rows.emplace_back(row.begin(), row.end());
      }
      check(basis, rows);
      require(basis.max_bits() > 256, "large-integer stress did not exceed 256 bits");
    }
    // Back-substitution can produce large rationals even with a sparse basis.
    {
      onebit::ExactBasis basis(64);
      Matrix rows;
      for (std::size_t k = 0; k < 63; ++k) {
        std::vector<long> row(64);
        row[k] = 1;
        row[k + 1] = -1000000000;
        basis.append(row);
        rows.emplace_back(row.begin(), row.end());
      }
      check(basis, rows);
      require(mpz_sizeinbase(basis.witness().front().get_num().get_mpz_t(), 2) > 1800,
              "large-rational stress did not exceed 1800 bits");
    }
    std::cout << "PASS exact-basis: 2500 randomized matrices, " << append_attempts
              << " append attempts, " << dependent_rows << " dependent rows, "
              << refinements << " refinements; independent rational-RREF comparison\n";
    return EXIT_SUCCESS;
  } catch (const std::exception& error) {
    std::cerr << "FAIL exact-basis: " << error.what() << '\n';
    return EXIT_FAILURE;
  }
}
