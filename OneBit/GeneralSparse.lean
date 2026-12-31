import OneBit.LowerBound
import OneBit.LowerBoundScale
import OneBit.SparseEstimate

/-!
# Counting sparse histories for arbitrary real constants

The estimate holds uniformly for all populations of size at least 1024.
The generating-function argument also covers a zero horizon and thresholds
larger than the horizon. We retain the full input factor N on the left,
even when one value is reserved for the leader on the right.
-/

namespace OneBit.GeneralSparse

open OneBit.LowerBoundScale

/-- A horizon coefficient independent of the population and the input universe. -/
noncomputable def coefficient (C D : ℝ) : ℝ := 1 / (128 * (C + D))

theorem coefficient_pos {C D : ℝ} (hC : 1 ≤ C) (hD : 1 ≤ D) :
    0 < coefficient C D := by
  unfold coefficient
  positivity

/-- The ceiling costs at most one extra active round. -/
theorem threshold_upper {C : ℝ} (hC : 1 ≤ C) (n T : ℕ) (hn : 2 ≤ n) :
    (⌈2 * C * (T : ℝ) / ((n : ℝ) - 1)⌉₊ : ℝ) ≤ 4 * C * T / n + 1 := by
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith
  have hd : 0 < (n : ℝ) - 1 := by linarith
  have hratio : 2 * C * (T : ℝ) / ((n : ℝ) - 1) ≤ 4 * C * T / n := by
    apply (div_le_div_iff₀ hd hp).mpr
    linarith only [mul_nonneg (show 0 ≤ C * T by positivity)
      (show 0 ≤ (n : ℝ) - 2 by linarith)]
  exact (Nat.ceil_lt_add_one
    (show 0 ≤ 2 * C * (T : ℝ) / ((n : ℝ) - 1) by positivity)).le.trans
      (add_le_add_left hratio 1)

/-- The exponent in the generating-function estimate, including the input
factor and the ceiling error, is strictly below the binomial lower bound. -/
theorem exponent_gap {C D n N T R : ℝ} (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hn : 1024 ≤ n) (hN : 2 * n ≤ N) (hT0 : 0 ≤ T)
    (hR : R ≤ 4 * C * T / n + 1)
    (hT : T ≤ coefficient C D * (n ^ 2 * Real.log (N / n) / Real.log n)) :
    Real.log N + (R * Real.log n + D * T / n) <
      (n - 1) * Real.log (N / n) := by
  have hp : 0 < n := by linarith
  have hNp : 0 < N := by linarith
  have hlog := log_large_lower hn
  have hL := log_ratio_lower hp hN
  have hTdiv : T ≤ n ^ 2 * Real.log (N / n) / (128 * (C + D) * Real.log n) := by
    refine hT.trans_eq ?_
    rw [coefficient, div_mul_div_comm, one_mul]
  have hscaled : 128 * (C + D) * (T / n) * Real.log n ≤ n * Real.log (N / n) := by
    apply (mul_le_mul_iff_of_pos_right hp).mp
    calc
      _ = T * (128 * (C + D) * Real.log n) := by field_simp
      _ ≤ n ^ 2 * Real.log (N / n) := (le_div_iff₀ (by positivity)).mp hTdiv
      _ = (n * Real.log (N / n)) * n := by ring
  have hRlog : R * Real.log n ≤ 4 * C * (T / n) * Real.log n + Real.log n := by
    refine (mul_le_mul_of_nonneg_right hR (show 0 ≤ Real.log n by linarith)).trans_eq ?_
    ring
  have hDlog : D * T / n ≤ 4 * D * (T / n) * Real.log n := by
    calc
      _ = D * (T / n) := by ring
      _ ≤ D * (T / n) * (4 * Real.log n) :=
        le_mul_of_one_le_right (by positivity) (by linarith)
      _ = _ := by ring
  have hlogN : Real.log N = Real.log n + Real.log (N / n) := by
    rw [Real.log_div hNp.ne' hp.ne']
    ring
  have hscale : n / 2 ≤ n * Real.log (N / n) := by
    linarith only [mul_le_mul_of_nonneg_left hL hp.le]
  have hsmall := mul_le_mul_of_nonneg_right hn (show 0 ≤ Real.log (N / n) by linarith)
  linarith only [hscaled, hRlog, hDlog, hlogN, log_large_upper hn, hscale, hsmall, hp]

/-- A stronger estimate for every admissible horizon. The right-hand side
uses the universe with one reserved value and omits the factor (n−1)/2. -/
theorem sparse_count_strict_lt_choose {C D : ℝ} (hC : 1 ≤ C) (hD : 1 ≤ D)
    (n N T : ℕ) (hn : 1024 ≤ n) (hN : 2 * n ≤ N)
    (hT : (T : ℝ) ≤ coefficient C D *
      ((n : ℝ) ^ 2 * Real.log ((N : ℝ) / n) / Real.log n)) :
    let R := ⌈2 * C * (T : ℝ) / ((n : ℝ) - 1)⌉₊
    (N : ℝ) * (∑ r ∈ Finset.range (R + 1), (Nat.choose T r : ℝ) * D ^ r) <
      (Nat.choose (N - 1) (n - 1) : ℝ) := by
  intro R
  have hnr : (1024 : ℝ) ≤ n := by exact_mod_cast hn
  have hNr : (2 : ℝ) * n ≤ N := by exact_mod_cast hN
  have hp : (0 : ℝ) < n := by linarith
  have hNp : (0 : ℝ) < N := by linarith
  have hupper := SparseEstimate.weighted_binomial_exp_bound T R (n : ℝ) D
    (by linarith) (by linarith)
  have hgap := exponent_gap hC hD hnr hNr (Nat.cast_nonneg T)
    (threshold_upper hC n T (by omega)) hT
  calc
    _ ≤ (N : ℝ) * Real.exp ((R : ℝ) * Real.log n + D * T / n) :=
      mul_le_mul_of_nonneg_left hupper hNp.le
    _ = Real.exp (Real.log N + ((R : ℝ) * Real.log n + D * T / n)) := by
      conv_rhs => rw [Real.exp_add, Real.exp_log hNp]
    _ < Real.exp (((n : ℝ) - 1) * Real.log ((N : ℝ) / n)) := Real.exp_lt_exp.mpr hgap
    _ = ((N : ℝ) / n) ^ (n - 1) := by
      have he : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      rw [← he, Real.exp_nat_mul, Real.exp_log (div_pos hNp hp)]
    _ ≤ _ := LowerBound.corrected_choose_lower_ratio N n (by omega) (by omega)

/-- The rounded estimate with a reserved leader value and an explicit coefficient. -/
theorem quiet_history_count_corrected {C D : ℝ} (hC : 1 ≤ C) (hD : 1 ≤ D)
    (n N : ℕ) (hn : 1024 ≤ n) (hN : 2 * n ≤ N) :
    let T := ⌊coefficient C D * ((n : ℝ) ^ 2 * Real.log ((N : ℝ) / n) / Real.log n)⌋₊
    let R := ⌈2 * C * (T : ℝ) / ((n : ℝ) - 1)⌉₊
    (N : ℝ) * (∑ r ∈ Finset.range (R + 1), (Nat.choose T r : ℝ) * D ^ r) <
      ((n : ℝ) - 1) / 2 * (Nat.choose (N - 1) (n - 1) : ℝ) := by
  intro T R
  have hnr : (1024 : ℝ) ≤ n := by exact_mod_cast hn
  have hNr : (2 : ℝ) * n ≤ N := by exact_mod_cast hN
  have hlog := log_large_lower hnr
  have hL := log_ratio_lower (show (0 : ℝ) < n by linarith) hNr
  have hc := coefficient_pos hC hD
  have hT : (T : ℝ) ≤ coefficient C D *
      ((n : ℝ) ^ 2 * Real.log ((N : ℝ) / n) / Real.log n) :=
    Nat.floor_le (by positivity)
  exact (sparse_count_strict_lt_choose hC hD n N T hn hN hT).trans_le
    (le_mul_of_one_le_left (by positivity) (by linarith))

/-- The general sparse-history lemma as stated, for real C,D ≥ 1 and
the original binomial coefficient. The uniform threshold is explicit. -/
theorem quiet_history_count (C D : ℝ) (hC : 1 ≤ C) (hD : 1 ≤ D) :
    ∃ c : ℝ, 0 < c ∧ ∀ n N : ℕ, 1024 ≤ n → 2 * n ≤ N →
      let T := ⌊c * ((n : ℝ) ^ 2 * Real.log ((N : ℝ) / n) / Real.log n)⌋₊
      let R := ⌈2 * C * (T : ℝ) / ((n : ℝ) - 1)⌉₊
      (N : ℝ) * (∑ r ∈ Finset.range (R + 1), (Nat.choose T r : ℝ) * D ^ r) <
        ((n : ℝ) - 1) / 2 * (Nat.choose N (n - 1) : ℝ) := by
  refine ⟨coefficient C D, coefficient_pos hC hD, ?_⟩
  intro n N hn hN T R
  have hnr : (1024 : ℝ) ≤ n := by exact_mod_cast hn
  have hchoose : (Nat.choose (N - 1) (n - 1) : ℝ) ≤ Nat.choose N (n - 1) := by
    exact_mod_cast Nat.choose_le_choose (n - 1) (Nat.sub_le N 1)
  exact (quiet_history_count_corrected hC hD n N hn hN).trans_le
    (mul_le_mul_of_nonneg_left hchoose (by linarith))

end OneBit.GeneralSparse
