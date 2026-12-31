import OneBit.IntegerCost

/-!
# Canonical list representation of the digit-arithmetic model

`Nat.bits` is a little-endian list without a zero at its high end. A zero is
the empty list. `smartCons` preserves this representation, including when
consing a zero on zero. Consequently head, tail, cons, and the zero test in
the digit algorithms are bounded list operations. In particular, their cost
does not assume unit-cost arithmetic on unbounded natural numbers.

The list programs below use Boolean full-adder/subtractor circuits and list
operations. Their results and charges refine the denotational programs in
`IntegerCost`. Their width parameters denote unary loop counters.
-/

namespace OneBit.BinaryRepresentation

open IntegerCost

/-- Constant-size canonical cons: inspect the low digit and whether the tail
is empty, and either return empty or allocate one digit. -/
def smartCons (b : Bool) (tail : List Bool) : List Bool :=
  if b = false ∧ tail = [] then [] else b :: tail

theorem bits_eq_nil_iff (n : ℕ) : n.bits = [] ↔ n = 0 := by
  constructor
  · intro h
    have hs := Nat.size_eq_bits_len n
    rw [h] at hs
    have hp := Nat.lt_size_self n
    simp only [List.length_nil] at hs
    rw [← hs] at hp
    simpa using hp
  · rintro rfl
    rfl

theorem bits_length (n : ℕ) : n.bits.length = n.size := Nat.size_eq_bits_len n

theorem bits_head (n : ℕ) : n.bits.headI.toNat = n % 2 := by
  rw [← Nat.bodd_eq_bits_head, Nat.mod_two_of_bodd]

theorem bits_tail (n : ℕ) : n.bits.tail = (n / 2).bits :=
  (Nat.div2_bits_eq_tail n).symm

theorem smartCons_bits (b : Bool) (n : ℕ) :
    smartCons b n.bits = (2 * n + b.toNat).bits := by
  cases b
  · by_cases hn : n = 0
    · subst n
      simp [smartCons]
    · simp [smartCons, bits_eq_nil_iff, hn, Nat.bit0_bits n hn]
  · simp [smartCons]

theorem head_bits_eq_decide (n : ℕ) : n.bits.headI = decide (n % 2 = 1) := by
  have h := bits_head n
  cases he : n.bits.headI <;> simp_all

/-- A ripple subtractor whose data registers are literal digit lists. -/
def subtractBits : ℕ → Bool → List Bool → List Bool → (List Bool × Bool) × ℕ
  | 0, c, _, _ => (([], c), 1)
  | k + 1, c, a, b =>
    let v := ![a.headI, b.headI, c]
    let digit := sumCircuit.eval v
    let borrow := borrowCircuit.eval v
    let p := subtractBits k borrow a.tail b.tail
    ((smartCons digit p.1.1, p.1.2), p.2 + 16)

theorem subtractBits_refines (k : ℕ) (c : Bool) (a b : ℕ) :
    subtractBits k c a.bits b.bits =
      (((subtract k c a b).1.bits, (subtract k c a b).2), subtractionTicks k) := by
  induction k generalizing c a b with
  | zero => rfl
  | succ k ih =>
    have hd := subDigit_circuit (a % 2) (b % 2) c
      (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    simp only [subtractBits, head_bits_eq_decide, bits_tail, ih, smartCons_bits]
    simp only [subtract, hd, subtractionTicks]
    congr 1

/-- A ripple adder using the six-gate full-adder circuit. -/
def addBits : ℕ → Bool → List Bool → List Bool → List Bool × ℕ
  | 0, c, _, _ => (smartCons c [], 1)
  | k + 1, c, a, b =>
    let v := ![a.headI, b.headI, c]
    let digit := sumCircuit.eval v
    let carry := carryCircuit.eval v
    let p := addBits k carry a.tail b.tail
    (smartCons digit p.1, p.2 + 16)

theorem addBits_refines (k : ℕ) (c : Bool) (a b : ℕ) :
    addBits k c a.bits b.bits = ((add k c a b).bits, subtractionTicks k) := by
  induction k generalizing c a b with
  | zero => cases c <;> simp [addBits, add, smartCons, subtractionTicks]
  | succ k ih =>
    have hd := addDigit_circuit (a % 2) (b % 2) c
      (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    simp only [addBits, head_bits_eq_decide, bits_tail, ih, smartCons_bits]
    simp only [add, hd, subtractionTicks]
    congr 1

/-- Long division with literal canonical-list quotient and remainder. -/
def divideBits (w : ℕ) : ℕ → List Bool → List Bool → (List Bool × List Bool) × ℕ
  | 0, _, _ => (([], []), 1)
  | k + 1, a, b =>
    let p := divideBits w k a.tail b
    let t := smartCons a.headI p.1.2
    let s := subtractBits w false t b
    let z := if s.1.2 then (smartCons false p.1.1, t)
      else (smartCons true p.1.1, s.1.1)
    (z, p.2 + s.2 + 8)

theorem divideBits_refines (w k a b : ℕ) :
    divideBits w k a.bits b.bits =
      (((divide w k a b).1.bits, (divide w k a b).2.bits), divisionTicks w k) := by
  induction k generalizing a with
  | zero => simp [divideBits, divide, divisionTicks]
  | succ k ih =>
    simp only [divideBits, bits_tail, ih, smartCons_bits, bits_head, subtractBits_refines]
    simp only [divide, divisionTicks]
    split_ifs <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.add_zero]
    all_goals congr 1; ring

/-- Shift-and-add multiplication on canonical digit lists. -/
def multiplyBits (w : ℕ) : ℕ → List Bool → List Bool → List Bool × ℕ
  | 0, _, _ => ([], 1)
  | k + 1, a, b =>
    let p := multiplyBits w k a b.tail
    let s := addBits w false (if b.headI then a else []) (smartCons false p.1)
    (s.1, p.2 + s.2 + 8)

theorem multiplyBits_refines (w k a b : ℕ) :
    multiplyBits w k a.bits b.bits = ((multiply w k a b).bits, divisionTicks w k) := by
  induction k generalizing b with
  | zero => simp [multiplyBits, multiply, divisionTicks]
  | succ k ih =>
    simp only [multiplyBits, bits_tail, ih, head_bits_eq_decide, smartCons_bits,
      Bool.toNat_false, Nat.add_zero, decide_eq_true_eq]
    split_ifs with hb
    · rw [addBits_refines]
      simp only [multiply, hb, ↓reduceIte, divisionTicks]
      congr 1
      ring
    · change ((addBits w false (Nat.bits 0) (2 * multiply w k a (b / 2)).bits).1,
          divisionTicks w k + (addBits w false (Nat.bits 0)
            (2 * multiply w k a (b / 2)).bits).2 + 8) = _
      rw [addBits_refines]
      simp only [multiply, hb, ↓reduceIte, divisionTicks]
      congr 1
      ring

/-- Euclid's registers are canonical lists, so its zero test is a test for
the empty constructor, not a scan through a padded list. -/
def gcdBitsLoop (L : ℕ) : ℕ → List Bool → List Bool → List Bool × ℕ
  | 0, a, _ => (a, 1)
  | fuel + 1, a, b =>
    if b = [] then (a, 1) else
      let d := divideBits (L + 1) L a b
      let p := gcdBitsLoop L fuel b d.1.2
      (p.1, p.2 + d.2 + 4)

theorem gcdBitsLoop_refines (L fuel a b : ℕ) :
    gcdBitsLoop L fuel a.bits b.bits = ((gcdLoop L fuel a b).1.bits,
      (gcdLoop L fuel a b).2) := by
  induction fuel generalizing a b with
  | zero => rfl
  | succ fuel ih =>
    simp only [gcdBitsLoop, bits_eq_nil_iff, divideBits_refines, ih,
      gcdLoop, divideCounted_spec]
    split_ifs <;> rfl

def gcdBits (L : ℕ) (a b : List Bool) : List Bool × ℕ :=
  gcdBitsLoop L (2 * L + 1) a b

theorem gcdBits_refines (L a b : ℕ) : gcdBits L a.bits b.bits =
    ((gcdCounted L a b).1.bits, (gcdCounted L a b).2) :=
  gcdBitsLoop_refines L _ a b

/-- A complete normalizer using only digit-list gcd and long division. -/
def normalizeBits (L : ℕ) (a b : List Bool) : (List Bool × List Bool) × ℕ :=
  let g := gcdBits L a b
  let p := divideBits (L + 1) L a g.1
  let q := divideBits (L + 1) L b g.1
  ((p.1.1, q.1.1), g.2 + p.2 + q.2 + 8)

theorem normalizeBits_refines (L a b : ℕ) :
    normalizeBits L a.bits b.bits =
      (((normalizeCounted L a b).1.1.bits, (normalizeCounted L a b).1.2.bits),
        (normalizeCounted L a b).2) := by
  simp only [normalizeBits, gcdBits_refines, divideBits_refines,
    normalizeCounted, divideCounted_spec]

/-- Correct canonical normalization with the polynomial charge, for the
literal list implementation rather than only its natural denotation. -/
theorem normalizeBits_spec (L a b : ℕ) (ha : a < 2 ^ L) (hb : b < 2 ^ L)
    (hb0 : 0 < b) :
    (normalizeBits L a.bits b.bits).1 = ((a / a.gcd b).bits, (b / a.gcd b).bits) ∧
      (normalizeBits L a.bits b.bits).2 ≤ 100 * (L + 1) ^ 3 := by
  rw [normalizeBits_refines]
  constructor
  · rw [normalizeCounted_value L a b ha hb hb0]
  · exact (normalizeCounted_cost L a b ha hb hb0).trans (normalizationTicks_bound L)

end OneBit.BinaryRepresentation
