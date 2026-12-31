import Mathlib

/-! Explicit uniform logarithmic estimates for the lower bound.
The constants are deliberately conservative: n ≥ 1024 and c = 1/128.
All logarithms are natural. No asymptotic assumptions are hidden. -/

namespace OneBit.LowerBoundScale

theorem log_two_lower : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at h ⊢
  exact h

theorem log_two_upper : Real.log 2 ≤ (1 : ℝ) := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at h
  exact h

theorem log_large_lower {n : ℝ} (hn : 1024 ≤ n) : 1 ≤ Real.log n := by
  have hfour : (1 : ℝ) ≤ Real.log 4 := by
    have hp := Real.log_pow (2 : ℝ) 2
    norm_num at hp
    linarith [log_two_lower]
  exact hfour.trans (Real.log_le_log (by norm_num) (by linarith))

theorem log_large_upper {n : ℝ} (hn : 1024 ≤ n) : Real.log n ≤ n / 64 := by
  have hnpos : 0 < n := by linarith
  have hd := Real.log_le_sub_one_of_pos (show 0 < n / 256 by positivity)
  rw [Real.log_div (ne_of_gt hnpos) (by norm_num)] at hd
  have hp := Real.log_pow (2 : ℝ) 8
  norm_num at hp
  have h256 : Real.log (256 : ℝ) ≤ 8 := by linarith [log_two_upper]
  linarith

theorem log_ratio_lower {n N : ℝ} (hn : 0 < n) (hN : 2 * n ≤ N) :
    (1 : ℝ) / 2 ≤ Real.log (N / n) := by
  apply log_two_lower.trans
  apply Real.log_le_log (by norm_num)
  exact (le_div_iff₀ hn).mpr (by linarith)

/-- The numerical separation of the two exponential counts. -/
theorem exponent_gap {n N T R : ℝ}
    (hn : 1024 ≤ n) (hN : 2 * n ≤ N) (hTnonneg : 0 ≤ T)
    (hR : R ≤ 16 * T / n + 1)
    (hT : T ≤ n ^ 2 * Real.log (N / n) / (128 * Real.log n)) :
    Real.log (N - 1) + R * Real.log n + 3 * T / n <
      (n - 1) * Real.log (N / n) := by
  have hnpos : 0 < n := by linarith
  have hNpos : 0 < N := by linarith
  have hNmpos : 0 < N - 1 := by linarith
  have hlog := log_large_lower hn
  have hlogup := log_large_upper hn
  have hL := log_ratio_lower hnpos hN
  have hTn : 0 ≤ T / n := div_nonneg hTnonneg hnpos.le
  have hTmul : T * (128 * Real.log n) ≤ n ^ 2 * Real.log (N / n) :=
    (le_div_iff₀ (by positivity : 0 < 128 * Real.log n)).mp hT
  have hscaled : 128 * (T / n) * Real.log n ≤ n * Real.log (N / n) := by
    apply (mul_le_mul_iff_of_pos_right hnpos).mp
    calc
      (128 * (T / n) * Real.log n) * n = T * (128 * Real.log n) := by
        field_simp
      _ ≤ n ^ 2 * Real.log (N / n) := hTmul
      _ = (n * Real.log (N / n)) * n := by ring
  have hscaled' : 128 * (T / n) ≤ n * Real.log (N / n) := by
    nlinarith
  have hRlog := mul_le_mul_of_nonneg_right hR (show 0 ≤ Real.log n by linarith)
  have hlogN : Real.log (N - 1) ≤ Real.log n + Real.log (N / n) := by
    rw [Real.log_div (ne_of_gt hNpos) (ne_of_gt hnpos)]
    have := Real.log_le_log hNmpos (show N - 1 ≤ N by linarith)
    linarith
  have hLscale : n / 2 ≤ n * Real.log (N / n) := by nlinarith
  have hLsmall : 1024 * Real.log (N / n) ≤ n * Real.log (N / n) :=
    mul_le_mul_of_nonneg_right hn (by linarith)
  have hpos : 0 < n * Real.log (N / n) := mul_pos hnpos (by linarith)
  have hRlog' : R * Real.log n ≤ 16 * (T / n) * Real.log n + Real.log n := by
    calc
      _ ≤ (16 * T / n + 1) * Real.log n := hRlog
      _ = _ := by ring
  have hthree : 3 * T / n = 3 * (T / n) := by ring
  rw [hthree]
  nlinarith

/-- The proof uses this explicit integer time horizon. -/
noncomputable def horizon (n N : ℕ) : ℕ :=
  ⌊(n : ℝ) ^ 2 * Real.log ((N : ℝ) / n) / (128 * Real.log n)⌋₊

/-- At least half the nonleaders have this many or fewer active rounds. -/
noncomputable def quietThreshold (n T : ℕ) : ℕ :=
  ⌈8 * (T : ℝ) / ((n : ℝ) - 1)⌉₊

theorem quietThreshold_budget (n T : ℕ) (hn : 2 ≤ n) :
    8 * T ≤ (n - 1) * quietThreshold n T := by
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < (n : ℝ) - 1 := by linarith
  have h := Nat.le_ceil (8 * (T : ℝ) / ((n : ℝ) - 1))
  have hb := (div_le_iff₀ hd).mp h
  have he : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  change 8 * T ≤ (n - 1) * Nat.ceil (8 * (T : ℝ) / ((n : ℝ) - 1))
  exact_mod_cast (show (8 : ℝ) * T ≤ ((n - 1 : ℕ) : ℝ) *
      Nat.ceil (8 * (T : ℝ) / ((n : ℝ) - 1)) by rw [he]; nlinarith)

theorem quietThreshold_upper (n T : ℕ) (hn : 2 ≤ n) :
    (quietThreshold n T : ℝ) ≤ 16 * (T : ℝ) / n + 1 := by
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hd : 0 < (n : ℝ) - 1 := by linarith
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ 8 * (T : ℝ) / ((n : ℝ) - 1) by positivity)
  have hratio : 8 * (T : ℝ) / ((n : ℝ) - 1) ≤ 16 * (T : ℝ) / n := by
    apply (div_le_div_iff₀ hd hnpos).mpr
    nlinarith [show (0 : ℝ) ≤ T from Nat.cast_nonneg T]
  unfold quietThreshold
  linarith

theorem horizon_upper (n N : ℕ) (hn : 1024 ≤ n) (hN : 2 * n ≤ N) :
    (horizon n N : ℝ) ≤
      (n : ℝ) ^ 2 * Real.log ((N : ℝ) / n) / (128 * Real.log n) := by
  have hnr : (1024 : ℝ) ≤ n := by exact_mod_cast hn
  have hNr : (2 : ℝ) * n ≤ N := by exact_mod_cast hN
  have hlog := log_large_lower hnr
  have hL := log_ratio_lower (show (0 : ℝ) < n by linarith) hNr
  apply Nat.floor_le
  positivity

end OneBit.LowerBoundScale
