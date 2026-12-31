import OneBit.IntegerCost
import OneBit.RationalCost
import OneBit.PrimitiveSize

/-! Actual binary arithmetic implementations of the charged rational primitives. -/
namespace OneBit.RationalPrimitiveBridge

open OneBit.IntegerCost

/-- Sign plus magnitude, with constant-size sign handling. -/
def signed (negative : Bool) (a : ℕ) : ℤ := if negative then -(a : ℤ) else a

def negative : ℤ → Bool
  | .ofNat _ => false
  | .negSucc _ => true

@[simp] theorem signed_abs (s : Bool) (a : ℕ) : (signed s a).natAbs = a := by
  cases s <;> simp [signed]

@[simp] theorem signed_original (a : ℤ) : signed (negative a) a.natAbs = a := by
  cases a <;> rfl

/-- Package the actual reduced numerator and denominator without invoking
another gcd or rational smart constructor. Proof fields erase at runtime. -/
def pack (s : Bool) (p : ℕ × ℕ) (hd : p.2 ≠ 0) (hc : p.1.Coprime p.2) : ℚ where
  num := signed s p.1
  den := p.2
  den_nz := hd
  reduced := by simpa using hc

/-- The result comes from the binary gcd and two binary long divisions. -/
def normalize (L : ℕ) (s : Bool) (a b : ℕ)
    (ha : a < 2 ^ L) (hb : b < 2 ^ L) (hb0 : 0 < b) : ℚ × ℕ :=
  let z := normalizeCounted L a b
  (pack s z.1
    (by rw [normalizeCounted_value L a b ha hb hb0]
        exact Nat.ne_of_gt (Nat.div_gcd_pos_of_pos_right _ hb0))
    (by rw [normalizeCounted_value L a b ha hb hb0]
        exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ hb0)), z.2 + 2)

theorem normalize_value (L : ℕ) (s : Bool) (a b : ℕ)
    (ha : a < 2 ^ L) (hb : b < 2 ^ L) (hb0 : 0 < b) :
    (normalize L s a b ha hb hb0).1 = (signed s a : ℚ) / (b : ℚ) := by
  have hg : (a.gcd b : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.gcd_pos_of_pos_right a hb0))
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hb0)
  rw [← Rat.num_div_den (normalize L s a b ha hb hb0).1]
  change ((signed s (normalizeCounted L a b).1.1 : ℤ) : ℚ) /
    ((normalizeCounted L a b).1.2 : ℚ) = _
  rw [normalizeCounted_value L a b ha hb hb0]
  cases s <;> simp only [signed, Bool.false_eq_true, ↓reduceIte,
    Int.cast_neg, Int.cast_natCast]
  · rw [Nat.cast_div (Nat.gcd_dvd_left a b) hg, Nat.cast_div (Nat.gcd_dvd_right a b) hg]
    field_simp
  · rw [Nat.cast_div (Nat.gcd_dvd_left a b) hg, Nat.cast_div (Nat.gcd_dvd_right a b) hg]
    field_simp

theorem normalize_cost (L : ℕ) (s : Bool) (a b : ℕ)
    (ha : a < 2 ^ L) (hb : b < 2 ^ L) (hb0 : 0 < b) :
    (normalize L s a b ha hb hb0).2 ≤ 100 * (L + 1) ^ 3 + 2 := by
  exact Nat.add_le_add_right ((normalizeCounted_cost L a b ha hb hb0).trans
    (normalizationTicks_bound L)) 2

/-- Binary signed addition uses one ripple add, or a comparison/subtraction
and (only if required) a second subtraction with reversed magnitudes. -/
def signedAdd (L : ℕ) (s t : Bool) (a b : ℕ) : ℤ × ℕ :=
  if s = t then
    let z := addCounted L false a b
    (signed s z.1, z.2 + 2)
  else
    let z := subtractCounted L false a b
    if z.1.2 then
      let w := subtractCounted L false b a
      (signed t w.1.1, z.2 + w.2 + 4)
    else (signed s z.1.1, z.2 + 4)

theorem signedAdd_value (L : ℕ) (s t : Bool) (a b : ℕ)
    (ha : a < 2 ^ L) (hb : b < 2 ^ L) :
    (signedAdd L s t a b).1 = signed s a + signed t b := by
  unfold signedAdd
  by_cases he : s = t
  · rw [if_pos he, addCounted_spec, add_spec L false a b ha hb]
    subst t
    cases s <;> simp [signed, add_comm]
  · rw [if_neg he, subtractCounted_spec]
    dsimp only
    by_cases hlt : a < b
    · have hborrow := (subtract_compare L a b ha hb).mpr hlt
      rw [hborrow]
      simp only [↓reduceIte, subtractCounted_spec]
      rw [subtract_value L b a hb ha hlt.le]
      cases s <;> cases t <;> simp_all [signed] <;> omega
    · have hborrow : (subtract L false a b).2 = false := by
        apply Bool.eq_false_iff.mpr
        exact fun hh => hlt ((subtract_compare L a b ha hb).mp hh)
      rw [hborrow]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [subtract_value L a b ha hb (Nat.le_of_not_gt hlt)]
      cases s <;> cases t <;> simp_all [signed] <;> omega

theorem signedAdd_cost (L : ℕ) (s t : Bool) (a b : ℕ) :
    (signedAdd L s t a b).2 ≤ 2 * subtractionTicks L + 4 := by
  simp only [signedAdd, addCounted_spec, subtractCounted_spec]
  split_ifs <;> omega

@[simp] theorem signed_neg (s : Bool) (a : ℕ) : signed (!s) a = -signed s a := by
  cases s <;> simp [signed]

@[simp] theorem signed_mul (s t : Bool) (a b : ℕ) :
    signed (Bool.xor s t) (a * b) = signed s a * signed t b := by
  cases s <;> cases t <;> simp [signed]

@[simp] theorem signed_mul_nat (s : Bool) (a b : ℕ) :
    signed s (a * b) = signed s a * (b : ℤ) := by
  cases s <;> simp [signed]

abbrev Op := RationalCost.Op

def rawAdd (L : ℕ) (subtract : Bool) (q r : ℚ) : (ℤ × ℕ) × ℕ :=
  let a := multiplyCounted L L q.num.natAbs r.den
  let b := multiplyCounted L L r.num.natAbs q.den
  let d := multiplyCounted L L q.den r.den
  let z := signedAdd L (negative q.num)
    (if subtract then !(negative r.num) else negative r.num) a.1 b.1
  ((z.1, d.1), a.2 + b.2 + d.2 + z.2)

/-- The actual binary recipes before canonical gcd normalization. All
multiplications, additions and magnitude comparisons use verified routines. -/
def raw (op : Op) (L : ℕ) (q r : ℚ) : (ℤ × ℕ) × ℕ :=
  match op with
  | .add => rawAdd L false q r
  | .sub => rawAdd L true q r
  | .mul =>
    let a := multiplyCounted L L q.num.natAbs r.num.natAbs
    let d := multiplyCounted L L q.den r.den
    ((signed (Bool.xor (negative q.num) (negative r.num)) a.1, d.1), a.2 + d.2 + 2)
  | .div =>
    if r.num = 0 then ((0,1),1) else
      let a := multiplyCounted L L q.num.natAbs r.den
      let d := multiplyCounted L L q.den r.num.natAbs
      ((signed (Bool.xor (negative q.num) (negative r.num)) a.1, d.1), a.2 + d.2 + 2)

/-- Algebraic specification only; the executable recipe above uses digits. -/
def rawSpec (op : Op) (q r : ℚ) : ℤ × ℕ :=
  match op with
  | .add => (q.num * (r.den : ℤ) + r.num * (q.den : ℤ), q.den * r.den)
  | .sub => (q.num * (r.den : ℤ) - r.num * (q.den : ℤ), q.den * r.den)
  | .mul => (q.num * r.num, q.den * r.den)
  | .div => if r.num = 0 then (0,1) else
      (signed (Bool.xor (negative q.num) (negative r.num)) (q.num.natAbs * r.den),
        q.den * r.num.natAbs)

theorem rawAdd_cost (L : ℕ) (subtract : Bool) (q r : ℚ) :
    (rawAdd L subtract q r).2 ≤
      3 * divisionTicks L L + 2 * subtractionTicks L + 4 := by
  have h := signedAdd_cost L (negative q.num)
    (if subtract then !(negative r.num) else negative r.num)
    (multiply L L q.num.natAbs r.den) (multiply L L r.num.natAbs q.den)
  simp only [rawAdd, multiplyCounted_spec]
  omega

theorem raw_cost (op : Op) (L : ℕ) (q r : ℚ) :
    (raw op L q r).2 ≤ 3 * divisionTicks L L + 2 * subtractionTicks L + 4 := by
  cases op with
  | add => exact rawAdd_cost L false q r
  | sub => exact rawAdd_cost L true q r
  | mul => simp only [raw, multiplyCounted_spec]; omega
  | div =>
      simp only [raw, multiplyCounted_spec]
      split_ifs <;> omega

theorem rawSpec_den_pos (op : Op) (q r : ℚ) : 0 < (rawSpec op q r).2 := by
  cases op with
  | add | sub | mul => exact Nat.mul_pos q.den_pos r.den_pos
  | div =>
    simp only [rawSpec]
    split_ifs with hr
    · exact Nat.zero_lt_one
    · exact Nat.mul_pos q.den_pos (Int.natAbs_pos.mpr hr)

theorem rawSpec_correct (op : Op) (q r : ℚ) :
    ((rawSpec op q r).1 : ℚ) / ((rawSpec op q r).2 : ℚ) = op.eval q r := by
  have hq : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hr : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  cases op with
  | add =>
    simp only [rawSpec, RationalCost.Op.eval, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    rw [add_div, mul_div_mul_right _ _ hr, mul_comm (q.den : ℚ), mul_div_mul_right _ _ hq]
    rw [Rat.num_div_den, Rat.num_div_den]
  | sub =>
    simp only [rawSpec, RationalCost.Op.eval, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    rw [sub_div, mul_div_mul_right _ _ hr, mul_comm (q.den : ℚ), mul_div_mul_right _ _ hq]
    rw [Rat.num_div_den, Rat.num_div_den]
  | mul =>
    simp only [rawSpec, RationalCost.Op.eval, Int.cast_mul, Nat.cast_mul]
    rw [← div_mul_div_comm, Rat.num_div_den, Rat.num_div_den]
  | div =>
    simp only [rawSpec, RationalCost.Op.eval]
    split_ifs with hz
    · have hr0 : r = 0 := Rat.zero_of_num_zero hz
      simp [hr0]
    · have hmag : (r.num.natAbs : ℚ) ≠ 0 := by
        exact_mod_cast Int.natAbs_ne_zero.mpr hz
      have hqrepr : (signed (negative q.num) q.num.natAbs : ℚ) / (q.den : ℚ) = q := by
        rw [signed_original, Rat.num_div_den]
      have hrrepr : (signed (negative r.num) r.num.natAbs : ℚ) / (r.den : ℚ) = r := by
        rw [signed_original, Rat.num_div_den]
      conv_rhs => rw [← hqrepr, ← hrrepr]
      cases negative q.num <;> cases negative r.num <;>
        simp [signed] <;> field_simp

/-- Common workspace for one rational primitive, computed from local input
bit lengths. Its one extra bit holds a sum of cross-products. -/
def workspace (q r : ℚ) : ℕ := RationalCost.width q + RationalCost.width r + 1

theorem mul_value (L a b : ℕ) (ha : a < 2 ^ L) (hb : b < 2 ^ L)
    (hp : a * b < 2 ^ L) : (multiplyCounted L L a b).1 = a * b := by
  rw [multiplyCounted_spec, multiply_spec L L a b hb ha hp]

theorem raw_value (op : Op) (q r : ℚ) :
    (raw op (workspace q r) q r).1 = rawSpec op q r := by
  let L := workspace q r
  have hl (i : Fin 2) : PrimitiveSize.ratPart q i < 2 ^ L := PrimitiveSize.part_left_lt q r i
  have hr (i : Fin 2) : PrimitiveSize.ratPart r i < 2 ^ L := PrimitiveSize.part_right_lt q r i
  have hm (i j : Fin 2) :
      (multiplyCounted L L (PrimitiveSize.ratPart q i) (PrimitiveSize.ratPart r j)).1 =
        PrimitiveSize.ratPart q i * PrimitiveSize.ratPart r j :=
    mul_value L _ _ (hl i) (hr j) (PrimitiveSize.cross_workspace q r i j)
  have hrev : (multiplyCounted L L r.num.natAbs q.den).1 = r.num.natAbs * q.den :=
    mul_value L _ _ (hr 0) (hl 1) (by
      have hp : PrimitiveSize.ratPart q 1 * PrimitiveSize.ratPart r 0 < 2 ^ L :=
        PrimitiveSize.cross_workspace q r 1 0
      simpa [PrimitiveSize.ratPart, Nat.mul_comm] using hp)
  have hc (i j : Fin 2) : PrimitiveSize.ratPart q i * PrimitiveSize.ratPart r j < 2 ^ L :=
    PrimitiveSize.cross_workspace q r i j
  have h00 : (multiplyCounted L L q.num.natAbs r.num.natAbs).1 = q.num.natAbs * r.num.natAbs := by
    simpa [PrimitiveSize.ratPart] using hm 0 0
  have h01 : (multiplyCounted L L q.num.natAbs r.den).1 = q.num.natAbs * r.den := by
    simpa [PrimitiveSize.ratPart] using hm 0 1
  have h10 : (multiplyCounted L L q.den r.num.natAbs).1 = q.den * r.num.natAbs := by
    simpa [PrimitiveSize.ratPart] using hm 1 0
  have h11 : (multiplyCounted L L q.den r.den).1 = q.den * r.den := by
    simpa [PrimitiveSize.ratPart] using hm 1 1
  have hc01 : q.num.natAbs * r.den < 2 ^ L := by simpa [PrimitiveSize.ratPart] using hc 0 1
  have hcr : r.num.natAbs * q.den < 2 ^ L := by
    simpa [PrimitiveSize.ratPart, Nat.mul_comm] using hc 1 0
  cases op with
  | add =>
    change ((signedAdd L _ _ _ _).1, _) = _
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [h01, hrev, h11, signedAdd_value L _ _ _ _ hc01 hcr]
    simp only [signed_mul_nat, signed_original, rawSpec]
  | sub =>
    change ((signedAdd L _ _ _ _).1, _) = _
    simp only [↓reduceIte]
    rw [h01, hrev, h11, signedAdd_value L _ _ _ _ hc01 hcr]
    simp only [signed_neg, signed_mul_nat, signed_original, rawSpec, sub_eq_add_neg, neg_mul]
  | mul =>
    change (signed _ _, _) = _
    rw [h00, h11]
    simp only [signed_mul, signed_original, rawSpec]
  | div =>
    unfold raw rawSpec
    split_ifs with hz
    · rfl
    · change (signed _ _, _) = _
      rw [h01, h10]

/-- All raw signed magnitudes and positive denominators fit the proved
workspace. This fact supplies erased proofs, not runtime tests or oracles. -/
theorem raw_bounds (op : Op) (q r : ℚ) :
    (raw op (workspace q r) q r).1.1.natAbs < 2 ^ workspace q r ∧
      (raw op (workspace q r) q r).1.2 < 2 ^ workspace q r ∧
      0 < (raw op (workspace q r) q r).1.2 := by
  rw [raw_value]
  have hsum : q.num.natAbs * r.den + r.num.natAbs * q.den < 2 ^ workspace q r := by
    simpa [PrimitiveSize.ratPart, Nat.mul_comm, workspace, RationalCost.width, PrimitiveSize.ratWidth] using PrimitiveSize.cross_sum_lt q r 0 1 1 0
  have hc00 : q.num.natAbs * r.num.natAbs < 2 ^ workspace q r := by
    simpa [PrimitiveSize.ratPart, workspace, RationalCost.width, PrimitiveSize.ratWidth] using PrimitiveSize.cross_workspace q r 0 0
  have hc01 : q.num.natAbs * r.den < 2 ^ workspace q r := by
    simpa [PrimitiveSize.ratPart, workspace, RationalCost.width, PrimitiveSize.ratWidth] using PrimitiveSize.cross_workspace q r 0 1
  have hc10 : q.den * r.num.natAbs < 2 ^ workspace q r := by
    simpa [PrimitiveSize.ratPart, workspace, RationalCost.width, PrimitiveSize.ratWidth] using PrimitiveSize.cross_workspace q r 1 0
  have hc11 : q.den * r.den < 2 ^ workspace q r := by
    simpa [PrimitiveSize.ratPart, workspace, RationalCost.width, PrimitiveSize.ratWidth] using PrimitiveSize.cross_workspace q r 1 1
  refine ⟨?_, ?_, rawSpec_den_pos op q r⟩
  · cases op with
    | add =>
      apply lt_of_le_of_lt (Int.natAbs_add_le _ _)
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using hsum
    | sub =>
      apply lt_of_le_of_lt (Int.natAbs_sub_le _ _)
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using hsum
    | mul => simpa only [rawSpec, Int.natAbs_mul] using hc00
    | div =>
      simp only [rawSpec]
      split_ifs
      · exact Nat.two_pow_pos _
      · simpa only [signed_abs] using hc01
  · cases op with
    | add | sub | mul => exact hc11
    | div =>
      simp only [rawSpec]
      split_ifs
      · apply Nat.one_lt_two_pow
        unfold workspace
        omega
      · exact hc10

/-- Complete counted rational primitive. Its returned rational is built from
computed canonical binary numerator/denominator fields. The 64L overhead
covers local width scans, unary workspace construction, signs and control. -/
def primitive (op : Op) (q r : ℚ) : ℚ × ℕ :=
  let L := workspace q r
  let z := raw op L q r
  let y := normalize L (negative z.1.1) z.1.1.natAbs z.1.2
    (raw_bounds op q r).1 (raw_bounds op q r).2.1 (raw_bounds op q r).2.2
  (y.1, z.2 + y.2 + 64 * L)

theorem primitive_value (op : Op) (q r : ℚ) : (primitive op q r).1 = op.eval q r := by
  simp only [primitive, normalize_value, signed_original]
  rw [raw_value]
  exact rawSpec_correct op q r

theorem primitive_cost (op : Op) (q r : ℚ) :
    (primitive op q r).2 ≤ RationalCost.primitiveCost q r := by
  have hraw := raw_cost op (workspace q r) q r
  have hnorm := normalize_cost (workspace q r)
    (negative (raw op (workspace q r) q r).1.1)
    (raw op (workspace q r) q r).1.1.natAbs (raw op (workspace q r) q r).1.2
    (raw_bounds op q r).1 (raw_bounds op q r).2.1 (raw_bounds op q r).2.2
  have htotal := PrimitiveSize.primitive_ticks_bound (workspace q r) (by unfold workspace; omega)
  change (raw op (workspace q r) q r).2 + _ + 64 * workspace q r ≤
    1024 * workspace q r ^ 4
  omega

end OneBit.RationalPrimitiveBridge
