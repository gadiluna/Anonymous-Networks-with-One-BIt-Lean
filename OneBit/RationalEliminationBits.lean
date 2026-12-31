import OneBit.RationalEliminationComplete
import OneBit.EliminationSize

/-!
# Bounds for the actual rational elimination operands

The stored kernel columns are determinant ratios. We clear denominators of
the completed system and bound its integer determinants, then bound the
canonical numerator and denominator of every computed surviving entry.
-/

namespace OneBit.RationalElimination

open scoped BigOperators

/-- A common positive denominator for a square rational matrix. -/
def commonDen {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) : ℕ :=
  ∏ i, ∏ j, (A i j).den

theorem commonDen_pos {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) : 0 < commonDen A := by
  unfold commonDen
  apply Finset.prod_pos
  intro i hi
  apply Finset.prod_pos
  intro j hj
  exact Rat.den_pos _

theorem den_dvd_commonDen {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (i j : Fin m) :
    (A i j).den ∣ commonDen A := by
  exact (Finset.dvd_prod_of_mem (fun j => (A i j).den) (Finset.mem_univ j)).trans
    (Finset.dvd_prod_of_mem (fun i => ∏ j, (A i j).den) (Finset.mem_univ i))

def clearMatrix {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) : Matrix (Fin m) (Fin m) ℤ :=
  fun i j => (A i j).num * (commonDen A / (A i j).den : ℕ)

theorem clearMatrix_cast {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (i j : Fin m) :
    (clearMatrix A i j : ℚ) = (commonDen A : ℚ) * A i j := by
  unfold clearMatrix
  have hdn : ((A i j).den : ℚ) ≠ 0 := by exact_mod_cast (Rat.den_nz (A i j))
  rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div (den_dvd_commonDen A i j) hdn]
  calc
    (A i j).num * ((commonDen A : ℚ) / (A i j).den) =
        (commonDen A : ℚ) * ((A i j).num / (A i j).den) := by ring
    _ = _ := by rw [Rat.num_div_den]

theorem commonDen_le {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (H : ℕ)
    (hden : ∀ i j, (A i j).den ≤ H) : commonDen A ≤ H ^ (m * m) := by
  unfold commonDen
  calc
    _ ≤ ∏ _i : Fin m, ∏ _j : Fin m, H := by
      apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      intro i hi
      apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      intro j hj
      exact hden i j
    _ = _ := by simp [← pow_mul]

theorem clearMatrix_natAbs_le {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (H : ℕ)
    (hnum : ∀ i j, (A i j).num.natAbs ≤ H) (i j : Fin m) :
    (clearMatrix A i j).natAbs ≤ H * commonDen A := by
  simp only [clearMatrix, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.mul_le_mul (hnum i j) (Nat.div_le_self _ _)

/-- Clear a zero/one right-hand side with the same denominator. -/
def clearRHS {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (b : Fin m → ℚ) : Fin m → ℤ :=
  fun i => if b i = 0 then 0 else commonDen A

theorem clearRHS_cast {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (b : Fin m → ℚ)
    (hb : ∀ i, b i = 0 ∨ b i = 1) (i : Fin m) :
    (clearRHS A b i : ℚ) = (commonDen A : ℚ) * b i := by
  rcases hb i with hi | hi <;> simp [clearRHS, hi]

theorem clearRHS_natAbs_le {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (b : Fin m → ℚ)
    (i : Fin m) : (clearRHS A b i).natAbs ≤ commonDen A := by
  unfold clearRHS
  split_ifs <;> simp

theorem clearMatrix_det_cast {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) :
    ((clearMatrix A).det : ℚ) = (commonDen A : ℚ) ^ m * A.det := by
  rw [Int.cast_det]
  have heq : (clearMatrix A).map (fun x : ℤ => (x : ℚ)) = (commonDen A : ℚ) • A := by
    ext i j
    exact clearMatrix_cast A i j
  rw [heq, Matrix.det_smul, Fintype.card_fin]

theorem clearMatrix_updateCol_det_cast {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ)
    (b : Fin m → ℚ) (hb : ∀ i, b i = 0 ∨ b i = 1) (j : Fin m) :
    (((clearMatrix A).updateCol j (clearRHS A b)).det : ℚ) =
      (commonDen A : ℚ) ^ m * (A.updateCol j b).det := by
  rw [Int.cast_det]
  have heq : ((clearMatrix A).updateCol j (clearRHS A b)).map (fun x : ℤ => (x : ℚ)) =
      (commonDen A : ℚ) • A.updateCol j b := by
    ext i k
    by_cases hk : k = j
    · simp [hk, clearRHS_cast A b hb i]
    · simp [hk, clearMatrix_cast A i k]
  rw [heq, Matrix.det_smul, Fintype.card_fin]

theorem clearMatrix_det_ne_zero {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ)
    (hA : A.det ≠ 0) : (clearMatrix A).det ≠ 0 := by
  have hD : (commonDen A : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (commonDen_pos A))
  intro hz
  have hh := clearMatrix_det_cast A
  rw [hz, Int.cast_zero] at hh
  exact (mul_ne_zero (pow_ne_zero m hD) hA) hh.symm

/-- Clearing denominators preserves every Cramer ratio exactly. -/
theorem determinant_ratio_clear {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ)
    (b : Fin m → ℚ) (hb : ∀ i, b i = 0 ∨ b i = 1) (j : Fin m) :
    (A.updateCol j b).det / A.det =
      (((clearMatrix A).updateCol j (clearRHS A b)).det : ℚ) / ((clearMatrix A).det : ℚ) := by
  rw [clearMatrix_updateCol_det_cast A b hb j, clearMatrix_det_cast]
  have hD : (commonDen A : ℚ) ^ m ≠ 0 :=
    pow_ne_zero m (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (commonDen_pos A)))
  exact (mul_div_mul_left _ _ hD).symm

/-- A polynomial bound on the binary magnitude of each stored rational entry. -/
def storedBits (m B : ℕ) : ℕ := m ^ 2 + B * (m ^ 2 + 1) * m

theorem clearMatrix_entry_le_two_pow {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (B : ℕ)
    (hnum : ∀ i j, (A i j).num.natAbs ≤ 2 ^ B)
    (hden : ∀ i j, (A i j).den ≤ 2 ^ B) (i j : Fin m) :
    (clearMatrix A i j).natAbs ≤ 2 ^ (B * (m ^ 2 + 1)) := by
  calc
    _ ≤ 2 ^ B * commonDen A := clearMatrix_natAbs_le A (2 ^ B) hnum i j
    _ ≤ 2 ^ B * (2 ^ B) ^ (m * m) := Nat.mul_le_mul_left _ (commonDen_le A _ hden)
    _ = _ := by
      rw [← pow_mul, ← pow_add]
      congr 1
      ring

theorem clearRHS_entry_le_two_pow {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ)
    (b : Fin m → ℚ) (B : ℕ) (hden : ∀ i j, (A i j).den ≤ 2 ^ B) (i : Fin m) :
    (clearRHS A b i).natAbs ≤ 2 ^ (B * (m ^ 2 + 1)) := by
  calc
    _ ≤ commonDen A := clearRHS_natAbs_le A b i
    _ ≤ (2 ^ B) ^ (m * m) := commonDen_le A _ hden
    _ ≤ 2 ^ B * (2 ^ B) ^ (m * m) := by
      have hpow : 1 ≤ 2 ^ B := Nat.one_le_pow B 2 (by decide)
      simpa only [one_mul] using Nat.mul_le_mul_right ((2 ^ B) ^ (m * m)) hpow
    _ = _ := by
      rw [← pow_mul, ← pow_add]
      congr 1
      ring

/-- Reduced numerators and denominators of rational Cramer solutions are
bounded using integer determinants after explicit denominator clearing. -/
theorem rational_cramer_size {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ)
    (hA : A.det ≠ 0) (b : Fin m → ℚ) (hb : ∀ i, b i = 0 ∨ b i = 1)
    (B : ℕ) (hnum : ∀ i j, (A i j).num.natAbs ≤ 2 ^ B)
    (hden : ∀ i j, (A i j).den ≤ 2 ^ B) (i : Fin m) :
    (((A.updateCol i b).det / A.det).num).natAbs ≤ 2 ^ storedBits m B ∧
      ((A.updateCol i b).det / A.det).den ≤ 2 ^ storedBits m B := by
  rw [determinant_ratio_clear A b hb i]
  apply EliminationSize.quotient_size_le _ _ (clearMatrix_det_ne_zero A hA)
  · apply EliminationSize.det_natAbs_le_two_pow _ (B * (m ^ 2 + 1))
    intro j k
    by_cases hk : k = i
    · simpa [hk] using clearRHS_entry_le_two_pow A b B hden j
    · simpa [hk] using clearMatrix_entry_le_two_pow A B hnum hden j k
  · exact EliminationSize.det_natAbs_le_two_pow _ (B * (m ^ 2 + 1))
      (clearMatrix_entry_le_two_pow A B hnum hden)

/-- The analysis completion contains only original coefficients and 0/1. -/
theorem completionMatrix_entry_size {m r : ℕ} (rows : Fin r → Row m)
    (hindep : LinearIndependent ℚ rows) (B : ℕ)
    (hnum : ∀ k i, (rows k i).num.natAbs ≤ 2 ^ B)
    (hden : ∀ k i, (rows k i).den ≤ 2 ^ B) (i j : Fin m) :
    ((completionMatrix rows hindep i j).num).natAbs ≤ 2 ^ B ∧
      (completionMatrix rows hindep i j).den ≤ 2 ^ B := by
  unfold completionMatrix completionRows
  cases he : completionEquiv rows hindep i with
  | inl k => exact ⟨hnum k j, hden k j⟩
  | inr k =>
    have hpow : 1 ≤ 2 ^ B := Nat.one_le_pow B 2 (by decide)
    by_cases hj : j = k.val <;> simp [hj, hpow]

/-- Explicit polynomial magnitude bound for every surviving actual matrix entry. -/
theorem surviving_entry_size {m r : ℕ} (rows : Fin r → Row m)
    (hindep : LinearIndependent ℚ rows) (B : ℕ)
    (hnum : ∀ k i, (rows k i).num.natAbs ≤ 2 ^ B)
    (hden : ∀ k i, (rows k i).den ≤ 2 ^ B)
    (f : Fin m) (hf : f ∈ (matrixState rows).free) (i : Fin m) :
    (((matrixState rows).col f i).num).natAbs ≤ 2 ^ storedBits m B ∧
      ((matrixState rows).col f i).den ≤ 2 ^ storedBits m B := by
  rw [column_eq_determinant_ratio rows hindep f hf i]
  apply rational_cramer_size _ (completionMatrix_det_ne_zero rows hindep)
    _ (completionRHS_zero_or_one rows hindep f) B
  · exact fun j k => (completionMatrix_entry_size rows hindep B hnum hden j k).1
  · exact fun j k => (completionMatrix_entry_size rows hindep B hnum hden j k).2

/-- Discarded columns are stored as the exact zero vector. -/
def ZeroInactive {m : ℕ} (s : ElimState m) : Prop :=
  ∀ j ∉ s.free, s.col j = 0

theorem initial_zeroInactive (m : ℕ) : ZeroInactive (initial m) := by
  intro j hj
  simp [initial] at hj

theorem pivotStep_zeroInactive {m : ℕ} (s : ElimState m) (a : Row m) (p : Fin m)
    (hz : ZeroInactive s) (hp : a ⬝ᵥ s.col p ≠ 0) : ZeroInactive (pivotStep s a p) := by
  intro j hj
  by_cases hjp : j = p
  · subst j
    exact pivotStep_pivot_zero s a p hp
  · have hjold : j ∉ s.free := by
      intro hmem
      exact hj (Finset.mem_erase.mpr ⟨hjp, hmem⟩)
    simp [pivotStep, hz j hjold]

theorem step_zeroInactive {m : ℕ} (s : ElimState m) (a : Row m)
    (hz : ZeroInactive s) : ZeroInactive (step s a) := by
  unfold step
  rw [materialize_eq]
  split_ifs with hp
  · exact pivotStep_zeroInactive s a _ hz
      (Finset.mem_filter.mp (Finset.min'_mem (candidates s a) hp)).2
  · exact hz

theorem fold_zeroInactive {m : ℕ} (rows : List (Row m)) (s : ElimState m)
    (hz : ZeroInactive s) : ZeroInactive (rows.foldl step s) := by
  induction rows generalizing s with
  | nil => exact hz
  | cons a rows ih => exact ih (step s a) (step_zeroInactive s a hz)

theorem matrixState_zeroInactive {m r : ℕ} (rows : Fin r → Row m) :
    ZeroInactive (matrixState rows) := fold_zeroInactive _ _ (initial_zeroInactive m)

/-- Every actual stored entry, including discarded zero columns, has canonical
numerator and denominator with at most a polynomial number of binary digits. -/
theorem stored_entry_size {m r : ℕ} (rows : Fin r → Row m)
    (hindep : LinearIndependent ℚ rows) (B : ℕ)
    (hnum : ∀ k i, (rows k i).num.natAbs ≤ 2 ^ B)
    (hden : ∀ k i, (rows k i).den ≤ 2 ^ B) (j i : Fin m) :
    (((matrixState rows).col j i).num).natAbs ≤ 2 ^ storedBits m B ∧
      ((matrixState rows).col j i).den ≤ 2 ^ storedBits m B := by
  by_cases hj : j ∈ (matrixState rows).free
  · exact surviving_entry_size rows hindep B hnum hden j hj i
  · rw [matrixState_zeroInactive rows j hj]
    simp [Nat.one_le_pow]

end OneBit.RationalElimination
