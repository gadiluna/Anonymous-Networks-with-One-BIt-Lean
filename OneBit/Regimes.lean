import OneBit.DistinctExecution
import OneBit.UpperBounds

/-!
# Explicit comparisons for different input universe sizes

All logarithms are natural. The lower scale includes the factor 1/128
from the stabilization theorem. The input-set upper bound includes the
constants in the physical first-return bound and the change of log base.
-/

namespace OneBit.Regimes

open OneBit.LowerBoundScale

/-- Every worst-case stabilization bound exceeds this scale when
n ≥ 1024 and N ≥ 2n. -/
noncomputable def lowerScale (n N : ℝ) : ℝ :=
  n ^ 2 * Real.log (N / n) / (128 * Real.log n)

/-- A worst-case communication bound for the input-set algorithm. -/
noncomputable def inputSetUpper (n N U : ℝ) : ℝ := 30 * U * n * Real.log N

/-- The bound being compared is valid for the actual distributed program,
including length discovery and the final failed extraction test. -/
theorem input_set_rounds_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (hU : Fintype.card V ≤ U) (start : ℕ) (x : V → ℕ) (N : ℕ)
    (hN : 2 ≤ N) (hpos : ∀ v, 1 ≤ x v) (hbound : ∀ v, x v ≤ N) :
    ((DistinctExecution.call G U start x).rounds : ℝ) ≤
      inputSetUpper (Fintype.card V) N U := by
  have hcall := DistinctExecution.call_round_bound G hG U hU start x N hpos hbound
  have hcard : (DistinctExecution.inputs x).card ≤ Fintype.card V :=
    Finset.card_image_le.trans_eq Finset.card_univ
  have hcost := hcall.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (5 * U) hcard))
  calc
    _ ≤ 5 * (U : ℝ) * Fintype.card V * (Nat.clog 2 (N + 1) : ℝ) := by
      exact_mod_cast hcost
    _ ≤ 5 * (U : ℝ) * Fintype.card V * (6 * Real.log N) :=
      mul_le_mul_of_nonneg_left (UpperBounds.ceilLog_le_six_log N hN) (by positivity)
    _ = _ := by unfold inputSetUpper; ring

/-- Convert a real power threshold directly into a logarithmic separation. -/
theorem power_log_ratio {n N ε : ℝ} (hn : 0 < n) (hN : n ^ (1 + ε) ≤ N) :
    ε * Real.log n ≤ Real.log (N / n) := by
  have hp := Real.rpow_pos_of_pos hn (1 + ε)
  have h := Real.log_le_log hp hN
  rw [Real.log_rpow hn] at h
  rw [Real.log_div (hp.trans_le hN).ne' hn.ne']
  linarith

/-- In the power regime the coefficient of n² is at least ε/128. -/
theorem quadratic_lower_scale {n N ε : ℝ} (hn : 1024 ≤ n) (hN : n ^ (1 + ε) ≤ N) :
    ε / 128 * n ^ 2 ≤ lowerScale n N := by
  have hp : 0 < n := by linarith
  have hlog := log_large_lower hn
  unfold lowerScale
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_left (power_log_ratio hp hN) (sq_nonneg n)]

/-- A sufficient threshold on n for the lower-bound theorem's universe
condition and the quadratic corollary to hold simultaneously. -/
theorem quadratic_regime {n N ε : ℝ} (hn : 1024 ≤ n) (hε : 0 < ε)
    (hlarge : Real.exp (1 / ε) ≤ n) (hN : n ^ (1 + ε) ≤ N) :
    2 * n ≤ N ∧ ε / 128 * n ^ 2 ≤ lowerScale n N := by
  refine ⟨?_, quadratic_lower_scale hn hN⟩
  have hp : 0 < n := by linarith
  have hNp := (Real.rpow_pos_of_pos hp (1 + ε)).trans_le hN
  have h := Real.log_le_log (Real.exp_pos _) hlarge
  rw [Real.log_exp] at h
  apply (le_div_iff₀ hp).mp
  apply (Real.log_le_log_iff (by norm_num) (div_pos hNp hp)).mp
  apply log_two_upper.trans
  apply le_trans _ (power_log_ratio hp hN)
  linarith only [(div_le_iff₀ hε).mp h]

/-- For an exponential universe, c n ≥ 4 suffices to obtain a cubic
lower bound with constant c/512, including the cost of reserving log n. -/
theorem cubic_regime {n N c : ℝ} (hn : 1024 ≤ n) (hlarge : 4 ≤ c * n)
    (hN : (2 : ℝ) ^ (c * n * Real.log n) ≤ N) :
    2 * n ≤ N ∧ c / 512 * n ^ 3 ≤ lowerScale n N := by
  have hp : 0 < n := by linarith
  have hlog := log_large_lower hn
  have htwo : (0 : ℝ) < 2 := by norm_num
  have hpow := Real.rpow_pos_of_pos htwo (c * n * Real.log n)
  have hNp := hpow.trans_le hN
  have hlogN := Real.log_le_log hpow hN
  rw [Real.log_rpow htwo] at hlogN
  have ha := mul_le_mul_of_nonneg_right hlarge (show 0 ≤ Real.log n by linarith)
  have hb := mul_le_mul_of_nonneg_left log_two_lower
    (show 0 ≤ c * n * Real.log n by linarith)
  constructor
  · apply (Real.log_le_log_iff (by positivity) hNp).mp
    rw [Real.log_mul htwo.ne' hp.ne']
    linarith only [log_two_upper, hlog, ha, hb, hlogN]
  · have hpower : n ^ (1 + c * n / 4) ≤ N := by
      apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hp _) hNp).mp
      rw [Real.log_rpow hp]
      linarith only [ha, hb, hlogN]
    calc
      _ = c * n / 4 / 128 * n ^ 2 := by ring
      _ ≤ _ := quadratic_lower_scale hn hpower

/-- Separate the ratio of the two communication bounds from the choice
of an upper bound B on log N / log (N/n). -/
theorem input_set_ratio_of_log_le {n N U K B : ℝ} (hn : 1024 ≤ n) (hN : n < N)
    (hK : 0 ≤ K) (hU : U ≤ K * n) (hB : Real.log N ≤ B * Real.log (N / n)) :
    inputSetUpper n N U / lowerScale n N ≤ 3840 * K * B * Real.log n := by
  have hp : 0 < n := by linarith
  have hlog : 0 < Real.log n := by linarith [log_large_lower hn]
  have hlogN : 0 < Real.log N := Real.log_pos (by linarith)
  have hratio : 0 < Real.log (N / n) := Real.log_pos ((one_lt_div hp).mpr hN)
  unfold lowerScale inputSetUpper
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ 30 * (K * n) * n * Real.log N := by gcongr
    _ ≤ 30 * (K * n) * n * (B * Real.log (N / n)) :=
      mul_le_mul_of_nonneg_left hB (by positivity)
    _ = _ := by field_simp; ring

/-- For N ≥ 2n and a linear size bound, the gap is at most quadratic in log n. -/
theorem input_set_ratio_log_squared {n N U K : ℝ} (hn : 1024 ≤ n) (hN : 2 * n ≤ N)
    (hK : 0 ≤ K) (hU : U ≤ K * n) :
    inputSetUpper n N U / lowerScale n N ≤ 11520 * K * (Real.log n) ^ 2 := by
  have hp : 0 < n := by linarith
  have hNp : 0 < N := by linarith
  have hlog := log_large_lower hn
  have hL := log_ratio_lower hp hN
  have hB : Real.log N ≤ 3 * Real.log n * Real.log (N / n) := by
    have hsplit := Real.log_div hNp.ne' hp.ne'
    linarith only [hsplit, mul_le_mul_of_nonneg_left hL (show 0 ≤ Real.log n by linarith),
      mul_le_mul_of_nonneg_right hlog (show 0 ≤ Real.log (N / n) by linarith)]
  exact (input_set_ratio_of_log_le hn (by linarith : n < N) hK hU hB).trans_eq (by ring)

/-- For N ≥ n^(1+ε), ε > 0, the gap drops to a single logarithmic factor. -/
theorem input_set_ratio_log {n N U K ε : ℝ} (hn : 1024 ≤ n) (hε : 0 < ε)
    (hN : n ^ (1 + ε) ≤ N) (hK : 0 ≤ K) (hU : U ≤ K * n) :
    inputSetUpper n N U / lowerScale n N ≤ 3840 * K * (1 + 1 / ε) * Real.log n := by
  have hp : 0 < n := by linarith
  have hNp := (Real.rpow_pos_of_pos hp (1 + ε)).trans_le hN
  have hlog : 0 < Real.log n := by linarith [log_large_lower hn]
  have hL := power_log_ratio hp hN
  have hsplit := Real.log_div hNp.ne' hp.ne'
  have hlt : n < N := by
    apply (Real.log_lt_log_iff hp hNp).mp
    linarith only [hL, hsplit, mul_pos hε hlog]
  apply input_set_ratio_of_log_le hn hlt hK hU
  have hdiv : Real.log n ≤ Real.log (N / n) / ε := by
    apply (le_div_iff₀ hε).mpr
    linarith only [hL]
  rw [add_mul, one_mul, one_div, mul_comm ε⁻¹, ← div_eq_mul_inv]
  linarith only [hsplit, hdiv]

/-- The common two-term cost for frequencies and multiplicities is
O(n³ log n) throughout the range log N ≤ B n log n and U ≤ K n. -/
theorem frequency_cubic_log {n N U K B : ℝ} (hn : 1 ≤ n)
    (hB : 0 ≤ B) (hN : Real.log N ≤ B * n * Real.log n) (hU0 : 0 ≤ U) (hU : U ≤ K * n) :
    U * n * Real.log N + U * n ^ 2 * Real.log n ≤ K * (B + 1) * n ^ 3 * Real.log n := by
  have hlog := Real.log_nonneg hn
  calc
    _ = U * n * (Real.log N + n * Real.log n) := by ring
    _ ≤ U * n * (B * n * Real.log n + n * Real.log n) := by gcongr
    _ ≤ K * n * n * (B * n * Real.log n + n * Real.log n) := by gcongr
    _ = _ := by ring

end OneBit.Regimes
