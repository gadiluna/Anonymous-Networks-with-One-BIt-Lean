import Mathlib

/-! Integer determinant and canonical rational operand bounds used in the
bit-complexity proof for exact local elimination. -/
namespace OneBit.EliminationSize

theorem det_natAbs_le {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) (H : ℕ)
    (hA : ∀ i j, (A i j).natAbs ≤ H) : A.det.natAbs ≤ m.factorial * H ^ m := by
  have h : |A.det| ≤ (m.factorial : ℤ) * (H : ℤ) ^ m := by
    simpa using (Matrix.det_le (abv := AbsoluteValue.abs)
      (fun i j => show |A i j| ≤ (H : ℤ) by
        rw [Int.abs_eq_natAbs]; exact_mod_cast hA i j))
  rw [Int.abs_eq_natAbs] at h
  exact_mod_cast h

theorem quotient_num_le (a b : ℤ) (hb : b ≠ 0) :
    (((a : ℚ) / (b : ℚ)).num).natAbs ≤ a.natAbs := by
  by_cases ha : a = 0
  · simp [ha]
  · have hd := Rat.num_dvd a hb
    have hle := Int.natAbs_le_of_dvd_ne_zero hd ha
    simpa only [Rat.divInt_eq_div] using hle

theorem quotient_den_le (a b : ℤ) (hb : b ≠ 0) :
    ((a : ℚ) / (b : ℚ)).den ≤ b.natAbs := by
  have hle := Int.natAbs_le_of_dvd_ne_zero (Rat.den_dvd a b) hb
  simpa only [Int.natAbs_natCast, Rat.divInt_eq_div] using hle

theorem quotient_size_le (a b : ℤ) (hb : b ≠ 0) (H : ℕ)
    (ha : a.natAbs ≤ H) (hbH : b.natAbs ≤ H) :
    (((a : ℚ) / (b : ℚ)).num).natAbs ≤ H ∧ ((a : ℚ) / (b : ℚ)).den ≤ H :=
  ⟨(quotient_num_le a b hb).trans ha, (quotient_den_le a b hb).trans hbH⟩

theorem factorial_mul_pow_le_two_pow (m B : ℕ) :
    m.factorial * (2 ^ B) ^ m ≤ 2 ^ (m ^ 2 + B * m) := by
  have hm : m ≤ 2 ^ m := Nat.le_of_lt (Nat.lt_two_pow_self)
  calc
    m.factorial * (2 ^ B) ^ m ≤ m ^ m * (2 ^ B) ^ m :=
      Nat.mul_le_mul_right _ (Nat.factorial_le_pow m)
    _ ≤ (2 ^ m) ^ m * (2 ^ B) ^ m := by gcongr
    _ = 2 ^ (m ^ 2 + B * m) := by rw [← pow_mul, ← pow_mul, ← pow_add, pow_two]

theorem det_natAbs_le_two_pow {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) (B : ℕ)
    (hA : ∀ i j, (A i j).natAbs ≤ 2 ^ B) :
    A.det.natAbs ≤ 2 ^ (m ^ 2 + B * m) :=
  (det_natAbs_le A (2 ^ B) hA).trans (factorial_mul_pow_le_two_pow m B)

/-- Both canonical numerator magnitude and positive denominator are bounded
by a power of two. This tracks operands of actual rational arithmetic. -/
def Height (q : ℚ) (B : ℕ) : Prop := q.num.natAbs ≤ 2 ^ B ∧ q.den ≤ 2 ^ B

theorem height_mono {q : ℚ} {A B : ℕ} (h : Height q A) (hAB : A ≤ B) : Height q B := by
  have hp : 2 ^ A ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hAB
  exact ⟨h.1.trans hp, h.2.trans hp⟩

theorem height_zero (B : ℕ) : Height 0 B := by
  constructor
  · simp
  · simpa using Nat.one_le_pow B 2 (by omega)

theorem height_neg {q : ℚ} {A : ℕ} (h : Height q A) : Height (-q) A := by
  simpa [Height] using h

theorem height_mul {q r : ℚ} {A B : ℕ} (hq : Height q A) (hr : Height r B) :
    Height (q * r) (A + B) := by
  have hqd : (q.den : ℤ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hrd : (r.den : ℤ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have he : q * r = ((q.num * r.num : ℤ) : ℚ) /
      (((q.den : ℤ) * (r.den : ℤ) : ℤ) : ℚ) := by
    simp only [Int.cast_mul, Int.cast_natCast, ← div_mul_div_comm, Rat.num_div_den]
  rw [he]
  apply quotient_size_le _ _ (mul_ne_zero hqd hrd)
  · simpa only [Int.natAbs_mul, pow_add] using Nat.mul_le_mul hq.1 hr.1
  · simpa only [Int.natAbs_mul, Int.natAbs_natCast, pow_add] using Nat.mul_le_mul hq.2 hr.2

theorem height_div {q r : ℚ} {A B : ℕ} (hq : Height q A) (hr : Height r B) :
    Height (q / r) (A + B) := by
  by_cases hr0 : r = 0
  · simp only [hr0, div_zero]
    exact height_zero _
  have hqd : (q.den : ℤ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hrn : r.num ≠ 0 := fun h => hr0 (Rat.zero_of_num_zero h)
  have he : q / r = ((q.num * (r.den : ℤ) : ℤ) : ℚ) /
      (((q.den : ℤ) * r.num : ℤ) : ℚ) := by
    rw [Rat.div_def', Rat.divInt_eq_div]
  rw [he]
  apply quotient_size_le _ _ (mul_ne_zero hqd hrn)
  · simpa only [Int.natAbs_mul, Int.natAbs_natCast, pow_add] using Nat.mul_le_mul hq.1 hr.2
  · simpa only [Int.natAbs_mul, Int.natAbs_natCast, pow_add] using Nat.mul_le_mul hq.2 hr.1

theorem height_add {q r : ℚ} {A B : ℕ} (hq : Height q A) (hr : Height r B) :
    Height (q + r) (A + B + 1) := by
  have hqd : (q.den : ℤ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hrd : (r.den : ℤ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have he : q + r = ((q.num * (r.den : ℤ) + r.num * (q.den : ℤ) : ℤ) : ℚ) /
      (((q.den : ℤ) * (r.den : ℤ) : ℤ) : ℚ) := by
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
    rw [add_div, mul_div_mul_right _ _ (show (r.den : ℚ) ≠ 0 by exact_mod_cast r.den_ne_zero)]
    rw [mul_comm (q.den : ℚ) (r.den : ℚ),
      mul_div_mul_right _ _ (show (q.den : ℚ) ≠ 0 by exact_mod_cast q.den_ne_zero)]
    exact (congrArg₂ (· + ·) q.num_div_den r.num_div_den).symm
  rw [he]
  apply quotient_size_le _ _ (mul_ne_zero hqd hrd)
  · calc
      _ ≤ (q.num * (r.den : ℤ)).natAbs + (r.num * (q.den : ℤ)).natAbs :=
        Int.natAbs_add_le _ _
      _ = q.num.natAbs * r.den + r.num.natAbs * q.den := by
        simp only [Int.natAbs_mul, Int.natAbs_natCast]
      _ ≤ 2 ^ A * 2 ^ B + 2 ^ B * 2 ^ A := Nat.add_le_add
        (Nat.mul_le_mul hq.1 hr.2) (Nat.mul_le_mul hr.1 hq.2)
      _ = 2 ^ (A + B + 1) := by rw [pow_add, pow_add]; ring
  · have hmul := Nat.mul_le_mul hq.2 hr.2
    have hpow : 2 ^ (A + B) ≤ 2 ^ (A + B + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    simpa only [Int.natAbs_mul, Int.natAbs_natCast, pow_add] using
      hmul.trans (by simpa only [pow_add] using hpow)

theorem height_sub {q r : ℚ} {A B : ℕ} (hq : Height q A) (hr : Height r B) :
    Height (q - r) (A + B + 1) := by
  simpa only [sub_eq_add_neg] using height_add hq (height_neg hr)

theorem height_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) (E : ℕ)
    (hf : ∀ i ∈ s, Height (f i) E) : Height (∑ i ∈ s, f i) (s.card * (E + 1)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using height_zero 0
  | @insert a s ha ih =>
    have hterm := hf a (Finset.mem_insert_self _ _)
    have hrest := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hh := height_add hterm hrest
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    convert hh using 1
    ring

end OneBit.EliminationSize
