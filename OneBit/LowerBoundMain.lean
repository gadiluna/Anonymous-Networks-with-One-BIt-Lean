import OneBit.LowerBound
import OneBit.LowerBoundScale
import OneBit.SparseEstimate

/-! The uniform sparse-history inequality for the actual constants C=4,D=3.
The threshold n≥1024 and c=1/128 are explicit and independent of N. -/

namespace OneBit.LowerBoundMain

open OneBit.LowerBoundScale

/-- A stronger comparison than needed: the sparse codes are fewer than the
input sets alone, before multiplying by half the number of nonleaders. -/
theorem sparse_count_strict_lt_choose (n N T : ℕ)
    (hn : 1024 ≤ n) (hN : 2 * n ≤ N)
    (hT : (T : ℝ) ≤ (n : ℝ) ^ 2 * Real.log ((N : ℝ) / n) /
      (128 * Real.log n)) :
    (N - 1) * (∑ r ∈ Finset.range (quietThreshold n T + 1),
      Nat.choose T r * 3 ^ r) < Nat.choose (N - 1) (n - 1) := by
  have hnr : (1024 : ℝ) ≤ n := by exact_mod_cast hn
  have hNr : (2 : ℝ) * n ≤ N := by exact_mod_cast hN
  have hnpos : (0 : ℝ) < n := by linarith
  have hNpos : (0 : ℝ) < N := by linarith
  have hupper := SparseEstimate.correctedCount_upper_exp N n T (quietThreshold n T)
    (by omega) (by omega)
  have hgap := exponent_gap hnr hNr (show (0 : ℝ) ≤ T from Nat.cast_nonneg T)
    (quietThreshold_upper n T (by omega)) hT
  have hpower : Real.exp (((n : ℝ) - 1) * Real.log ((N : ℝ) / n)) =
      ((N : ℝ) / n) ^ (n - 1) := by
    have he : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [← he, Real.exp_nat_mul, Real.exp_log (div_pos hNpos hnpos)]
  have hbin := LowerBound.corrected_choose_lower_ratio N n (by omega) (by omega)
  have hlt : (((N - 1) * ∑ r ∈ Finset.range (quietThreshold n T + 1),
      Nat.choose T r * 3 ^ r : ℕ) : ℝ) < (Nat.choose (N - 1) (n - 1) : ℝ) := by
    calc
      _ ≤ _ := hupper
      _ < Real.exp (((n : ℝ) - 1) * Real.log ((N : ℝ) / n)) := Real.exp_lt_exp.mpr hgap
      _ = ((N : ℝ) / n) ^ (n - 1) := hpower
      _ ≤ _ := hbin
  exact_mod_cast hlt

/-- Corrected quiet-history counting lemma, with explicit universal constants.
The integer formulation is exactly what the pigeonhole argument needs. -/
theorem quiet_history_count (n N : ℕ) (hn : 1024 ≤ n) (hN : 2 * n ≤ N) :
    let T := horizon n N
    let R := quietThreshold n T
    2 * ((N - 1) * ∑ r ∈ Finset.range (R + 1), Nat.choose T r * 3 ^ r) <
      (n - 1) * Nat.choose (N - 1) (n - 1) := by
  dsimp only
  have hlt := sparse_count_strict_lt_choose n N (horizon n N) hn hN (horizon_upper n N hn hN)
  have hmul : 2 * Nat.choose (N - 1) (n - 1) ≤
      (n - 1) * Nat.choose (N - 1) (n - 1) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- The selected rounding also supplies the finite averaging premise. -/
theorem quiet_history_parameters (n N : ℕ) (hn : 1024 ≤ n) (hN : 2 * n ≤ N) :
    let T := horizon n N
    let R := quietThreshold n T
    8 * T ≤ (n - 1) * R ∧
    2 * ((N - 1) * ∑ r ∈ Finset.range (R + 1), Nat.choose T r * 3 ^ r) <
      (n - 1) * Nat.choose (N - 1) (n - 1) := by
  exact ⟨quietThreshold_budget n (horizon n N) (by omega), quiet_history_count n N hn hN⟩

end OneBit.LowerBoundMain
