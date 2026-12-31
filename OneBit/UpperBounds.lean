import OneBit.LowerBoundScale

/-! Explicit conversions from integer logarithmic round counts to the
paper's real-logarithm upper bounds. -/
namespace OneBit.UpperBounds

theorem ceilLog_add_two_le_six_log (M : ℕ) (hM : 2 ≤ M) :
    (Nat.clog 2 (M + 2) : ℝ) ≤ 6 * Real.log M := by
  have hMr : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hMp : (0 : ℝ) < M := by linarith
  have hl2 := LowerBoundScale.log_two_lower
  have hlM : (1 : ℝ) / 2 ≤ Real.log M :=
    hl2.trans (Real.log_le_log (by norm_num) hMr)
  have hlog : Real.log ((M : ℝ) + 2) ≤ Real.log 2 + Real.log M := by
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hMp)]
    exact Real.log_le_log (by positivity) (by linarith)
  have hnonneg : 0 ≤ Real.logb (2 : ℝ) ((M : ℝ) + 2) := by
    rw [Real.logb]
    exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
  have hceil := (Nat.ceil_lt_add_one hnonneg).le
  have he : Nat.ceil (Real.logb (2 : ℝ) ((M : ℝ) + 2)) = Nat.clog 2 (M + 2) := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using Real.natCeil_logb_natCast 2 (M + 2)
  rw [he, Real.logb] at hceil
  have hd : Real.log M / Real.log 2 ≤ 2 * Real.log M := by
    apply (div_le_iff₀ (by linarith : 0 < Real.log 2)).mpr
    nlinarith
  calc
    (Nat.clog 2 (M + 2) : ℝ) ≤ Real.log ((M : ℝ) + 2) / Real.log 2 + 1 := hceil
    _ ≤ (Real.log 2 + Real.log M) / Real.log 2 + 1 := by
      gcongr
    _ = Real.log M / Real.log 2 + 2 := by
      rw [add_div, div_self (show Real.log 2 ≠ 0 by linarith)]
      ring
    _ ≤ 6 * Real.log M := by linarith

theorem ceilLog_le_six_log (M : ℕ) (hM : 2 ≤ M) :
    (Nat.clog 2 (M + 1) : ℝ) ≤ 6 * Real.log M := by
  have h : (Nat.clog 2 (M + 1) : ℝ) ≤ Nat.clog 2 (M + 2) := by
    exact_mod_cast Nat.clog_mono_right 2 (show M + 1 ≤ M + 2 by omega)
  exact h.trans (ceilLog_add_two_le_six_log M hM)

/-- The complete frequency runtime's finite bound implies its stated
two-term logarithmic bound with an explicit universal constant. -/
theorem frequency_log_bound (rounds U n N : ℕ) (hn : 2 ≤ n) (hN : 2 ≤ N)
    (hcost : rounds ≤ 5 * U * n * Nat.clog 2 (N + 1) +
      11 * U * n * (n - 1) * Nat.clog 2 (n + 2)) :
    (rounds : ℝ) ≤ 66 * ((U : ℝ) * n * Real.log N +
      (U : ℝ) * n ^ 2 * Real.log n) := by
  have hNlog := ceilLog_le_six_log N hN
  have hnlog := ceilLog_add_two_le_six_log n hn
  have hcost' : (rounds : ℝ) ≤ 5 * (U : ℝ) * n * (Nat.clog 2 (N + 1) : ℝ) +
      11 * (U : ℝ) * n * (n - 1 : ℕ) * (Nat.clog 2 (n + 2) : ℝ) := by
    exact_mod_cast hcost
  have hnsub : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
  have hfirst := mul_le_mul_of_nonneg_left hNlog (show 0 ≤ 5 * (U : ℝ) * n by positivity)
  have hsecond := mul_le_mul_of_nonneg_left hnlog
    (show 0 ≤ 11 * (U : ℝ) * n * (n - 1 : ℕ) by positivity)
  have hln : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hlN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hsub := mul_le_mul_of_nonneg_left hnsub
    (show 0 ≤ 66 * (U : ℝ) * n * Real.log n by positivity)
  have hterm : 0 ≤ (U : ℝ) * n * Real.log N := by positivity
  nlinarith

end OneBit.UpperBounds
