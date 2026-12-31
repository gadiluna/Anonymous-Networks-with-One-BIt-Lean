import Mathlib

/-!
# A uniform analytic upper bound for sparse histories

The weighted binomial generating function avoids a Stirling estimate.
In particular, the truncation threshold may exceed the number of rounds:
terms beyond `T` vanish, and no hypothesis `R ≤ T` is required.
-/

namespace OneBit.SparseEstimate

open scoped BigOperators

/-- A truncated nonnegative binomial series never exceeds the full
binomial generating function, even when the truncation exceeds `T`. -/
theorem truncated_binomial_le (T R : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (∑ r ∈ Finset.range (R + 1), (Nat.choose T r : ℝ) * x ^ r) ≤ (1 + x) ^ T := by
  have hfull :
      (∑ r ∈ Finset.range (T + 1), (Nat.choose T r : ℝ) * x ^ r) = (1 + x) ^ T := by
    rw [show (1 : ℝ) + x = x + 1 by ring, add_pow]
    apply Finset.sum_congr rfl
    intro r hr
    simp [mul_comm]
  rw [← hfull]
  by_cases hRT : R ≤ T
  · apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    intro r hr hrnot
    positivity
  · have hTR : T + 1 ≤ R + 1 := by omega
    have heq :
        (∑ r ∈ Finset.range (T + 1), (Nat.choose T r : ℝ) * x ^ r) =
          ∑ r ∈ Finset.range (R + 1), (Nat.choose T r : ℝ) * x ^ r := by
      apply Finset.sum_subset (Finset.range_mono hTR)
      intro r hr hrnot
      have hTr : T < r := by
        have hh : T + 1 ≤ r := by simpa only [Finset.mem_range, not_lt] using hrnot
        omega
      simp [Nat.choose_eq_zero_of_lt hTr]
    exact heq.symm.le

/-- Weight the `r`th term by `n^r ≤ n^R`, and sum the resulting binomial
series. The parameter `d` is the number of possible active observations. -/
theorem weighted_binomial_bound (T R : ℕ) (n d : ℝ)
    (hn : 1 ≤ n) (hd : 0 ≤ d) :
    (∑ r ∈ Finset.range (R + 1), (Nat.choose T r : ℝ) * d ^ r) ≤
      n ^ R * (1 + d / n) ^ T := by
  have hnpos : 0 < n := by linarith
  have hddiv : 0 ≤ d / n := div_nonneg hd hnpos.le
  calc
    _ ≤ ∑ r ∈ Finset.range (R + 1),
        n ^ R * ((Nat.choose T r : ℝ) * (d / n) ^ r) := by
      apply Finset.sum_le_sum
      intro r hr
      have hrR : r ≤ R := by have := Finset.mem_range.mp hr; omega
      have hp : n ^ r ≤ n ^ R := pow_le_pow_right₀ hn hrR
      have heq : (Nat.choose T r : ℝ) * d ^ r =
          n ^ r * ((Nat.choose T r : ℝ) * (d / n) ^ r) := by
        rw [div_pow]
        field_simp
      rw [heq]
      exact mul_le_mul_of_nonneg_right hp (by positivity)
    _ = n ^ R * (∑ r ∈ Finset.range (R + 1),
        (Nat.choose T r : ℝ) * (d / n) ^ r) := (Finset.mul_sum _ _ _).symm
    _ ≤ n ^ R * (1 + d / n) ^ T :=
      mul_le_mul_of_nonneg_left (truncated_binomial_le T R (d / n) hddiv)
        (pow_nonneg hnpos.le R)

/-- Exponential form of the weighted generating-function bound. -/
theorem weighted_binomial_exp_bound (T R : ℕ) (n d : ℝ)
    (hn : 1 ≤ n) (hd : 0 ≤ d) :
    (∑ r ∈ Finset.range (R + 1), (Nat.choose T r : ℝ) * d ^ r) ≤
      Real.exp ((R : ℝ) * Real.log n + d * T / n) := by
  have hnpos : 0 < n := by linarith
  have hbase : 1 + d / n ≤ Real.exp (d / n) := by
    simpa only [add_comm] using Real.add_one_le_exp (d / n)
  calc
    _ ≤ n ^ R * (1 + d / n) ^ T := weighted_binomial_bound T R n d hn hd
    _ ≤ n ^ R * (Real.exp (d / n)) ^ T :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hbase T) (pow_nonneg hnpos.le R)
    _ = Real.exp ((R : ℝ) * Real.log n + d * T / n) := by
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hnpos]
      congr 1
      rw [← Real.exp_nat_mul]
      congr 1
      ring

/-- Uniform bound for the exact finite sparse-history count with three
possible active-round observations. -/
theorem sparseCount_upper_exp (n T R : ℕ) (hn : 1 ≤ n) :
    ((∑ r ∈ Finset.range (R + 1), Nat.choose T r * 3 ^ r : ℕ) : ℝ) ≤
      Real.exp ((R : ℝ) * Real.log n + 3 * (T : ℝ) / n) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
    weighted_binomial_exp_bound T R (n : ℝ) 3 hn' (by norm_num)

/-- Reserve one value for the leader and include the nonleader's input
in its history code. This is the exponential bound for the corrected
finite count used in the lower-bound comparison. -/
theorem correctedCount_upper_exp (N n T R : ℕ) (hN : 2 ≤ N) (hn : 1 ≤ n) :
    (((N - 1) * ∑ r ∈ Finset.range (R + 1), Nat.choose T r * 3 ^ r : ℕ) : ℝ) ≤
      Real.exp (Real.log ((N : ℝ) - 1) +
        (R : ℝ) * Real.log n + 3 * (T : ℝ) / n) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : 0 < (N : ℝ) - 1 := by linarith
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  rw [Nat.cast_mul, hcast]
  calc
    _ ≤ ((N : ℝ) - 1) * Real.exp ((R : ℝ) * Real.log n + 3 * (T : ℝ) / n) :=
      mul_le_mul_of_nonneg_left (sparseCount_upper_exp n T R hn) hNpos.le
    _ = _ := by
      conv_rhs => rw [add_assoc, Real.exp_add, Real.exp_log hNpos]

end OneBit.SparseEstimate
