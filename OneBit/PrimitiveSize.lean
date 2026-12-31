import OneBit.IntegerCost

/-! Operand workspace bounds and explicit domination of the verified binary
arithmetic recipes used to implement a rational primitive. -/
namespace OneBit.PrimitiveSize

def ratWidth (q : ℚ) : ℕ := q.num.natAbs.size + q.den.size
def ratPart (q : ℚ) : Fin 2 → ℕ := ![q.num.natAbs, q.den]

theorem ratWidth_pos (q : ℚ) : 0 < ratWidth q := by
  have hd : 0 < q.den.size := Nat.size_pos.mpr q.pos
  unfold ratWidth
  omega

theorem part_size_le (q : ℚ) (i : Fin 2) : (ratPart q i).size ≤ ratWidth q := by
  fin_cases i <;> simp [ratPart, ratWidth]

theorem part_lt (q : ℚ) (i : Fin 2) : ratPart q i < 2 ^ ratWidth q :=
  (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by omega) (part_size_le q i))

theorem part_left_lt (q r : ℚ) (i : Fin 2) :
    ratPart q i < 2 ^ (ratWidth q + ratWidth r + 1) :=
  (part_lt q i).trans_le (Nat.pow_le_pow_right (by omega) (by omega))

theorem part_right_lt (q r : ℚ) (i : Fin 2) :
    ratPart r i < 2 ^ (ratWidth q + ratWidth r + 1) :=
  (part_lt r i).trans_le (Nat.pow_le_pow_right (by omega) (by omega))

theorem cross_lt (q r : ℚ) (i j : Fin 2) :
    ratPart q i * ratPart r j < 2 ^ (ratWidth q + ratWidth r) := by
  calc
    _ ≤ ratPart q i * 2 ^ ratWidth r := Nat.mul_le_mul_left _ (part_lt r j).le
    _ < 2 ^ ratWidth q * 2 ^ ratWidth r :=
      Nat.mul_lt_mul_of_pos_right (part_lt q i) (by positivity)
    _ = _ := (pow_add _ _ _).symm

theorem cross_sum_lt (q r : ℚ) (i j k l : Fin 2) :
    ratPart q i * ratPart r j + ratPart q k * ratPart r l <
      2 ^ (ratWidth q + ratWidth r + 1) := by
  have h1 := cross_lt q r i j
  have h2 := cross_lt q r k l
  rw [pow_succ]
  omega

theorem cross_workspace (q r : ℚ) (i j : Fin 2) :
    ratPart q i * ratPart r j < 2 ^ (ratWidth q + ratWidth r + 1) :=
  (cross_lt q r i j).trans_le (Nat.pow_le_pow_right (by omega) (by omega))

/-- The entire conservative primitive recipe: three products, two binary
addition/subtraction passes, canonical normalization, and linear setup/sign
overhead, all within the same polynomial bound. -/
theorem primitive_ticks_bound (L : ℕ) (hL : 1 ≤ L) :
    3 * IntegerCost.divisionTicks L L + 2 * IntegerCost.subtractionTicks L + 4 +
      100 * (L + 1) ^ 3 + 2 + 64 * L ≤ 1024 * L ^ 4 := by
  have h12 : L ≤ L ^ 2 := by
    simpa using (Nat.pow_le_pow_right hL (by omega : 1 ≤ 2))
  have h23 : L ^ 2 ≤ L ^ 3 := Nat.pow_le_pow_right hL (by omega)
  have h34 : L ^ 3 ≤ L ^ 4 := Nat.pow_le_pow_right hL (by omega)
  have h1 : 1 ≤ L ^ 3 := Nat.one_le_pow _ _ hL
  unfold IntegerCost.divisionTicks IntegerCost.subtractionTicks
  nlinarith

end OneBit.PrimitiveSize
