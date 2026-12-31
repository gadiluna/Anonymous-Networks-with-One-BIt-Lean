#pragma once

#include <gmpxx.h>

#include <algorithm>
#include <cstddef>
#include <stdexcept>
#include <utility>
#include <vector>

namespace onebit {

// Incremental exact row-space representation.  Rows are primitive integer
// echelon rows with positive pivots.  The first free coordinate of witness()
// is one, all other free coordinates are zero: this is exactly the canonical
// witness obtained from rational RREF, without repeatedly computing RREF.
class ExactBasis {
 public:
  explicit ExactBasis(std::size_t width) : width_(width) {}

  std::size_t width() const noexcept { return width_; }
  std::size_t rank() const noexcept { return rows_.size(); }
  std::size_t max_bits() const noexcept { return max_bits_; }

  // Refinement retains every old class index and appends new classes.  Each
  // new column inherits its parent's entire constraint column.  In particular
  // no class cardinality, target frequency, or kernel vector enters the solver.
  void lift(const std::vector<std::size_t>& parent) {
    if (parent.size() < width_)
      throw std::invalid_argument("refinement cannot remove old columns");
    for (std::size_t j = 0; j < parent.size(); ++j) {
      if (parent[j] >= width_ || (j < width_ && parent[j] != j))
        throw std::invalid_argument("invalid refinement parent map");
    }
    for (auto& row : rows_) {
      row.value.reserve(parent.size());
      for (std::size_t j = width_; j < parent.size(); ++j)
        row.value.push_back(row.value[parent[j]]);
    }
    width_ = parent.size();
  }

  // The caller requires each new constraint to be independent.  Rejecting a
  // dependent row leaves the represented row space unchanged.
  void append(const std::vector<long>& row) {
    if (row.size() != width_)
      throw std::invalid_argument("constraint width mismatch");
    std::vector<mpz_class> v;
    v.reserve(width_);
    for (long x : row) {
      v.emplace_back(x);
      observe(v.back());
    }
    std::size_t first = first_nonzero(v, 0);
    mpz_class divisor, scale, multiple;
    for (const auto& basis : rows_) {
      const std::size_t p = basis.pivot;
      if (v[p] == 0) continue;
      mpz_gcd(divisor.get_mpz_t(), v[p].get_mpz_t(),
              basis.value[p].get_mpz_t());
      mpz_divexact(scale.get_mpz_t(), basis.value[p].get_mpz_t(),
                   divisor.get_mpz_t());
      mpz_divexact(multiple.get_mpz_t(), v[p].get_mpz_t(),
                   divisor.get_mpz_t());
      // A new pivot can precede existing pivots, so scaling starts at the
      // current first nonzero, rather than at the eliminated pivot.
      if (scale != 1) {
        for (std::size_t j = first; j < width_; ++j) {
          if (v[j] != 0) {
            mpz_mul(v[j].get_mpz_t(), v[j].get_mpz_t(), scale.get_mpz_t());
            observe(v[j]);
          }
        }
      }
      for (std::size_t j = p; j < width_; ++j) {
        if (basis.value[j] != 0) {
          mpz_submul(v[j].get_mpz_t(), multiple.get_mpz_t(),
                     basis.value[j].get_mpz_t());
          observe(v[j]);
        }
      }
      if (v[p] != 0) throw std::logic_error("exact pivot cancellation failed");
      first = first_nonzero(v, first);
      if (first == width_) break;
      primitive(v, first);
    }
    if (first == width_)
      throw std::domain_error("dependent constraint row");
    primitive(v, first);
    if (v[first] < 0)
      for (std::size_t j = first; j < width_; ++j)
        mpz_neg(v[j].get_mpz_t(), v[j].get_mpz_t());
    auto position = std::lower_bound(
        rows_.begin(), rows_.end(), first,
        [](const Row& r, std::size_t p) { return r.pivot < p; });
    rows_.insert(position, Row{first, std::move(v)});
  }

  std::vector<mpq_class> witness() const {
    std::size_t free = 0;
    for (const auto& row : rows_) {
      if (row.pivot != free) break;
      ++free;
    }
    if (free == width_)
      throw std::domain_error("full-rank matrix has no kernel witness");
    std::vector<mpq_class> q(width_);
    q[free] = 1;
    mpq_class sum, term;
    for (auto it = rows_.rbegin(); it != rows_.rend(); ++it) {
      const auto& row = *it;
      if (row.pivot > free) continue;
      sum = 0;
      // Coordinates above the chosen least free coordinate stay zero.
      for (std::size_t j = row.pivot + 1; j <= free; ++j) {
        if (row.value[j] == 0 || q[j] == 0) continue;
        mpz_mul(mpq_numref(term.get_mpq_t()), row.value[j].get_mpz_t(),
                mpq_numref(q[j].get_mpq_t()));
        mpz_set(mpq_denref(term.get_mpq_t()), mpq_denref(q[j].get_mpq_t()));
        mpq_canonicalize(term.get_mpq_t());
        mpq_add(sum.get_mpq_t(), sum.get_mpq_t(), term.get_mpq_t());
      }
      mpz_neg(mpq_numref(q[row.pivot].get_mpq_t()), mpq_numref(sum.get_mpq_t()));
      mpz_mul(mpq_denref(q[row.pivot].get_mpq_t()), mpq_denref(sum.get_mpq_t()),
              row.value[row.pivot].get_mpz_t());
      mpq_canonicalize(q[row.pivot].get_mpq_t());
    }
    return q;
  }

  std::vector<mpq_class> normalized() const {
    auto q = witness();
    mpq_class total = 0;
    for (const auto& x : q) total += x;
    if (total == 0)
      throw std::domain_error("kernel witness has zero coordinate sum");
    for (auto& x : q) x /= total;
    return q;
  }

  // A diagnostic only: checks an external invariant after constructing the
  // basis.  The masses are never used by append(), lift(), or witness().
  bool annihilates(const std::vector<std::size_t>& masses) const {
    if (masses.size() != width_)
      throw std::invalid_argument("mass vector width mismatch");
    mpz_class sum;
    for (const auto& row : rows_) {
      sum = 0;
      for (std::size_t j = row.pivot; j < width_; ++j)
        if (masses[j] != 0 && row.value[j] != 0)
          mpz_addmul_ui(sum.get_mpz_t(), row.value[j].get_mpz_t(), masses[j]);
      if (sum != 0) return false;
    }
    return true;
  }

 private:
  struct Row {
    std::size_t pivot;
    std::vector<mpz_class> value;
  };
  std::size_t width_;
  std::size_t max_bits_ = 0;
  std::vector<Row> rows_;

  static std::size_t first_nonzero(const std::vector<mpz_class>& v,
                                   std::size_t begin) {
    while (begin < v.size() && v[begin] == 0) ++begin;
    return begin;
  }

  void observe(const mpz_class& x) {
    if (x != 0) max_bits_ = std::max(max_bits_, mpz_sizeinbase(x.get_mpz_t(), 2));
  }

  static void primitive(std::vector<mpz_class>& v, std::size_t first) {
    mpz_class content;
    mpz_abs(content.get_mpz_t(), v[first].get_mpz_t());
    for (std::size_t j = first + 1; j < v.size() && content != 1; ++j)
      if (v[j] != 0)
        mpz_gcd(content.get_mpz_t(), content.get_mpz_t(), v[j].get_mpz_t());
    if (content != 1)
      for (std::size_t j = first; j < v.size(); ++j)
        if (v[j] != 0)
          mpz_divexact(v[j].get_mpz_t(), v[j].get_mpz_t(), content.get_mpz_t());
  }
};

}  // namespace onebit
