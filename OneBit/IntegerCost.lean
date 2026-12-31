import Mathlib

/-!
# Elementary binary arithmetic and Euclidean iteration bounds

The cost model is binary-list arithmetic: a Boolean operation and reading or
consing one binary digit cost one. Natural numbers below are the mathematical
denotations of these lists. Dividing by two, taking the low bit, and `2*x+b`
are respectively tail, head, and cons; they are not unit-cost operations on
an arbitrary machine integer. The binary algorithms recurse on digit lists.
-/
namespace OneBit.IntegerCost

/-- Euclid's actual remainder recurrence, with the number of divisions. -/
def euclid (a b : ℕ) : ℕ × ℕ :=
  if hb : b = 0 then (a, 0)
  else let p := euclid b (a % b); (p.1, p.2 + 1)
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero hb)

theorem euclid_correct (a b : ℕ) : (euclid a b).1 = Nat.gcd a b := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    rw [euclid]
    split_ifs with hb
    · simp [hb]
    · dsimp only
      rw [ih (a % b) (Nat.mod_lt _ (Nat.pos_of_ne_zero hb)) b]
      calc
        b.gcd (a % b) = (a % b).gcd b := Nat.gcd_comm _ _
        _ = b.gcd a := (Nat.gcd_rec b a).symm
        _ = a.gcd b := Nat.gcd_comm _ _

/-- After two nonterminal Euclidean divisions the second operand halves. -/
theorem two_step_halving (b r : ℕ) (hr : 0 < r) (hrb : r < b) :
    2 * (b % r) < b := by
  by_cases h : 2 * r ≤ b
  · have := Nat.mod_lt b hr
    omega
  · rw [Nat.mod_eq_sub_mod hrb.le, Nat.mod_eq_of_lt (by omega)]
    omega

theorem euclid_divisions_pow (k a b : ℕ) (hb : b < 2 ^ k) :
    (euclid a b).2 ≤ 2 * k + 1 := by
  induction k generalizing a b with
  | zero =>
    have hb0 : b = 0 := by simpa using hb
    simp [euclid, hb0]
  | succ k ih =>
    by_cases hb0 : b = 0
    · simp [euclid, hb0]
    have hr : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb0)
    by_cases hr0 : a % b = 0
    · rw [euclid, dif_neg hb0]
      simp [hr0, euclid]
    have hhalf := two_step_halving b (a % b) (Nat.pos_of_ne_zero hr0) hr
    have hsmall : b % (a % b) < 2 ^ k := by
      rw [pow_succ] at hb
      omega
    have hi := ih (a % b) (b % (a % b)) hsmall
    rw [euclid, dif_neg hb0, euclid, dif_neg hr0]
    dsimp only
    omega

theorem euclid_divisions_size (a b : ℕ) :
    (euclid a b).2 ≤ 2 * b.size + 1 := euclid_divisions_pow b.size a b (Nat.lt_size_self b)

/-- The low binary digit after subtraction, and the outgoing borrow.
All arithmetic inside this full subtractor has at most two bits. -/
def subDigit (a b : ℕ) (borrow : Bool) : ℕ × Bool :=
  ((a + 2 - (b + borrow.toNat)) % 2, decide (a < b + borrow.toNat))

theorem subDigit_spec (a b : ℕ) (borrow : Bool) (ha : a < 2) (hb : b < 2) :
    (subDigit a b borrow).1 < 2 ∧
      (subDigit a b borrow).1 + b + borrow.toNat =
        a + 2 * (subDigit a b borrow).2.toNat := by
  interval_cases a <;> interval_cases b <;> cases borrow <;> decide

/-- A ripple-borrow subtraction, scanning one low digit from each input in
each recursive step. The final Boolean also performs the comparison. -/
def subtract : ℕ → Bool → ℕ → ℕ → ℕ × Bool
  | 0, borrow, _, _ => (0, borrow)
  | k + 1, borrow, a, b =>
    let d := subDigit (a % 2) (b % 2) borrow
    let p := subtract k d.2 (a / 2) (b / 2)
    (2 * p.1 + d.1, p.2)

theorem subtract_spec (k : ℕ) (borrow : Bool) (a b : ℕ)
    (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    (subtract k borrow a b).1 < 2 ^ k ∧
      (subtract k borrow a b).1 + b + borrow.toNat =
        a + 2 ^ k * (subtract k borrow a b).2.toNat := by
  induction k generalizing borrow a b with
  | zero =>
    have ha0 : a = 0 := by simpa using ha
    have hb0 : b = 0 := by simpa using hb
    simp [subtract, ha0, hb0]
  | succ k ih =>
    have ha2 : a / 2 < 2 ^ k := by
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 2)).mpr
      simpa [pow_succ, Nat.mul_comm] using ha
    have hb2 : b / 2 < 2 ^ k := by
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 2)).mpr
      simpa [pow_succ, Nat.mul_comm] using hb
    have hd := subDigit_spec (a % 2) (b % 2) borrow
      (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    have hp := ih (subDigit (a % 2) (b % 2) borrow).2 (a / 2) (b / 2) ha2 hb2
    have hea := Nat.mod_add_div a 2
    have heb := Nat.mod_add_div b 2
    simp only [subtract]
    rw [pow_succ]
    constructor <;> nlinarith [hd.1, hd.2, hp.1, hp.2]

theorem subtract_compare (k a b : ℕ) (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    (subtract k false a b).2 = true ↔ a < b := by
  have hs := subtract_spec k false a b ha hb
  cases he : (subtract k false a b).2 <;> simp only [he, Bool.toNat_false, Bool.toNat_true,
    mul_zero, mul_one, Nat.add_zero, Bool.false_eq_true, false_iff, true_iff] at hs ⊢ <;> omega

theorem subtract_value (k a b : ℕ) (ha : a < 2 ^ k) (hb : b < 2 ^ k) (hle : b ≤ a) :
    (subtract k false a b).1 = a - b := by
  have hs := (subtract_spec k false a b ha hb).2
  have hno : (subtract k false a b).2 = false := by
    cases he : (subtract k false a b).2
    · rfl
    · have hh := (subtract_compare k a b ha hb).mp he
      omega
  simp only [hno, Bool.toNat_false, mul_zero, Nat.add_zero] at hs
  omega

/-- Each digit uses a full subtractor (at most eight Boolean operations),
two reads and one cons; 16 ticks conservatively include loop control. -/
def subtractionTicks (k : ℕ) : ℕ := 16 * k + 1

/-- Binary long division. `w` is the width of its compare/subtract workspace,
and `k` is the number of dividend bits remaining to scan. -/
def divide (w : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _ => (0, 0)
  | k + 1, a, b =>
    let p := divide w k (a / 2) b
    let t := 2 * p.2 + a % 2
    let s := subtract w false t b
    if s.2 then (2 * p.1, t) else (2 * p.1 + 1, s.1)

theorem divide_spec (w k a b : ℕ) (ha : a < 2 ^ k) (hb : 0 < b)
    (hbw : 2 * b ≤ 2 ^ w) :
    a = (divide w k a b).1 * b + (divide w k a b).2 ∧
      (divide w k a b).2 < b := by
  induction k generalizing a with
  | zero =>
    have ha0 : a = 0 := by simpa using ha
    simp [divide, ha0, hb]
  | succ k ih =>
    have ha2 : a / 2 < 2 ^ k := by
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 2)).mpr
      simpa [pow_succ, Nat.mul_comm] using ha
    have hp := ih (a / 2) ha2
    have hmod : a % 2 < 2 := Nat.mod_lt a (by omega)
    have hea := Nat.mod_add_div a 2
    let t := 2 * (divide w k (a / 2) b).2 + a % 2
    have htw : t < 2 ^ w := by dsimp [t]; omega
    have hb' : b < 2 ^ w := by omega
    have hs := subtract_spec w false t b htw hb'
    have hc := subtract_compare w t b htw hb'
    simp only [divide]
    change (let z : ℕ × ℕ := if (subtract w false t b).2 then
        (2 * (divide w k (a / 2) b).1, t) else
        (2 * (divide w k (a / 2) b).1 + 1, (subtract w false t b).1)
      a = z.1 * b + z.2 ∧ z.2 < b)
    dsimp only
    by_cases he : (subtract w false t b).2 = true
    · simp only [he, ↓reduceIte]
      have ht := hc.mp he
      dsimp only [t] at ht ⊢
      constructor <;> nlinarith [hp.1, hp.2]
    · have hfalse : (subtract w false t b).2 = false := Bool.eq_false_iff.mpr he
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      have hle : b ≤ t := Nat.le_of_not_gt (fun ht => he (hc.mpr ht))
      have hv := subtract_value w t b htw hb' hle
      rw [hv]
      dsimp only [t] at hle ⊢
      constructor <;> nlinarith [hp.1, hp.2, Nat.sub_add_cancel hle]

theorem divide_eq_div_mod (w k a b : ℕ) (ha : a < 2 ^ k) (hb : 0 < b)
    (hbw : 2 * b ≤ 2 ^ w) : divide w k a b = (a / b, a % b) := by
  have hs := divide_spec w k a b ha hb hbw
  apply Prod.ext
  · have hh : a / b = (divide w k a b).1 := by
      apply (Nat.div_eq_iff hb).mpr
      omega
    exact hh.symm
  · have hh : a % b = (divide w k a b).2 := by
      conv_lhs => rw [hs.1]
      simp [Nat.add_mod, Nat.mod_eq_of_lt hs.2]
    exact hh.symm

/-- Long division executes exactly k subtractor passes and k bit steps. -/
def divisionTicks (w k : ℕ) : ℕ := k * (subtractionTicks w + 8) + 1

theorem divisionTicks_quadratic (L : ℕ) :
    divisionTicks (L + 1) L ≤ 26 * (L + 1) ^ 2 := by
  unfold divisionTicks subtractionTicks
  nlinarith

/-- Boolean circuits make the constant digit-operation charge explicit. -/
inductive Circuit where
  | input : Fin 3 → Circuit
  | xor : Circuit → Circuit → Circuit
  | and : Circuit → Circuit → Circuit
  | or : Circuit → Circuit → Circuit
  | not : Circuit → Circuit

def Circuit.eval (v : Fin 3 → Bool) : Circuit → Bool
  | .input i => v i
  | .xor a b => Bool.xor (a.eval v) (b.eval v)
  | .and a b => a.eval v && b.eval v
  | .or a b => a.eval v || b.eval v
  | .not a => !(a.eval v)

def Circuit.gates : Circuit → ℕ
  | .input _ => 0
  | .xor a b | .and a b | .or a b => a.gates + b.gates + 1
  | .not a => a.gates + 1

def sumCircuit : Circuit := .xor (.xor (.input 0) (.input 1)) (.input 2)
def borrowCircuit : Circuit :=
  .or (.and (.not (.input 0)) (.or (.input 1) (.input 2))) (.and (.input 1) (.input 2))
def carryCircuit : Circuit :=
  .or (.and (.input 0) (.input 1)) (.and (.input 2) (.or (.input 0) (.input 1)))

theorem subtractor_gate_count : sumCircuit.gates + borrowCircuit.gates = 7 := rfl
theorem adder_gate_count : sumCircuit.gates + carryCircuit.gates = 6 := rfl

theorem subDigit_circuit (a b : ℕ) (c : Bool) (ha : a < 2) (hb : b < 2) :
    subDigit a b c =
      ((sumCircuit.eval ![decide (a = 1), decide (b = 1), c]).toNat,
        borrowCircuit.eval ![decide (a = 1), decide (b = 1), c]) := by
  interval_cases a <;> interval_cases b <;> cases c <;> decide

/-- Costed ripple subtraction. A digit frame contains the seven proved
gates, bounded digit reads/writes, and loop/control operations, at most16. -/
def subtractCounted : ℕ → Bool → ℕ → ℕ → (ℕ × Bool) × ℕ
  | 0, c, _, _ => ((0,c), 1)
  | k + 1, c, a, b =>
    let d := subDigit (a % 2) (b % 2) c
    let p := subtractCounted k d.2 (a / 2) (b / 2)
    ((2 * p.1.1 + d.1, p.1.2), p.2 + 16)

theorem subtractCounted_spec (k : ℕ) (c : Bool) (a b : ℕ) :
    subtractCounted k c a b = (subtract k c a b, subtractionTicks k) := by
  induction k generalizing c a b with
  | zero => rfl
  | succ k ih => simp only [subtractCounted, ih, subtract, subtractionTicks]; congr 1

def divideCounted (w : ℕ) : ℕ → ℕ → ℕ → (ℕ × ℕ) × ℕ
  | 0, _, _ => ((0,0),1)
  | k + 1, a, b =>
    let p := divideCounted w k (a / 2) b
    let t := 2 * p.1.2 + a % 2
    let s := subtractCounted w false t b
    (if s.1.2 then (2 * p.1.1, t) else (2 * p.1.1 + 1, s.1.1), p.2 + s.2 + 8)

theorem divideCounted_spec (w k a b : ℕ) :
    divideCounted w k a b = (divide w k a b, divisionTicks w k) := by
  induction k generalizing a with
  | zero => simp [divideCounted, divide, divisionTicks]
  | succ k ih =>
    simp only [divideCounted, ih, subtractCounted_spec, divide, divisionTicks]
    congr 1
    ring

def addDigit (a b : ℕ) (carry : Bool) : ℕ × Bool :=
  ((a + b + carry.toNat) % 2, decide (2 ≤ a + b + carry.toNat))

theorem addDigit_spec (a b : ℕ) (c : Bool) (ha : a < 2) (hb : b < 2) :
    (addDigit a b c).1 + 2 * (addDigit a b c).2.toNat = a + b + c.toNat := by
  interval_cases a <;> interval_cases b <;> cases c <;> decide

theorem addDigit_circuit (a b : ℕ) (c : Bool) (ha : a < 2) (hb : b < 2) :
    addDigit a b c =
      ((sumCircuit.eval ![decide (a = 1), decide (b = 1), c]).toNat,
        carryCircuit.eval ![decide (a = 1), decide (b = 1), c]) := by
  interval_cases a <;> interval_cases b <;> cases c <;> decide

def add : ℕ → Bool → ℕ → ℕ → ℕ
  | 0, c, _, _ => c.toNat
  | k + 1, c, a, b =>
    let d := addDigit (a % 2) (b % 2) c
    2 * add k d.2 (a / 2) (b / 2) + d.1

theorem add_spec (k : ℕ) (c : Bool) (a b : ℕ) (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    add k c a b = a + b + c.toNat := by
  induction k generalizing c a b with
  | zero =>
    have ha0 : a = 0 := by simpa using ha
    have hb0 : b = 0 := by simpa using hb
    simp [add, ha0, hb0]
  | succ k ih =>
    have ha2 : a / 2 < 2 ^ k := by
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 2)).mpr
      simpa [pow_succ, Nat.mul_comm] using ha
    have hb2 : b / 2 < 2 ^ k := by
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 2)).mpr
      simpa [pow_succ, Nat.mul_comm] using hb
    have hd := addDigit_spec (a % 2) (b % 2) c
      (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    rw [add, ih _ _ _ ha2 hb2]
    have := Nat.mod_add_div a 2
    have := Nat.mod_add_div b 2
    omega

def addCounted : ℕ → Bool → ℕ → ℕ → ℕ × ℕ
  | 0, c, _, _ => (c.toNat, 1)
  | k + 1, c, a, b =>
    let d := addDigit (a % 2) (b % 2) c
    let p := addCounted k d.2 (a / 2) (b / 2)
    (2 * p.1 + d.1, p.2 + 16)

theorem addCounted_spec (k : ℕ) (c : Bool) (a b : ℕ) :
    addCounted k c a b = (add k c a b, subtractionTicks k) := by
  induction k generalizing c a b with
  | zero => rfl
  | succ k ih => simp only [addCounted, ih, add, subtractionTicks]; congr 1

/-- Shift-and-add multiplication, with a fixed padded workspace. -/
def multiply (w : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, a, b =>
    let p := multiply w k a (b / 2)
    add w false (if b % 2 = 1 then a else 0) (2 * p)

theorem multiply_spec (w k a b : ℕ) (hb : b < 2 ^ k)
    (ha : a < 2 ^ w) (hp : a * b < 2 ^ w) : multiply w k a b = a * b := by
  induction k generalizing b with
  | zero =>
    have hb0 : b = 0 := by simpa using hb
    simp [multiply, hb0]
  | succ k ih =>
    have hb2 : b / 2 < 2 ^ k := by
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 2)).mpr
      simpa [pow_succ, Nat.mul_comm] using hb
    have hp2 : a * (b / 2) < 2 ^ w :=
      lt_of_le_of_lt (Nat.mul_le_mul_left a (Nat.div_le_self _ _)) hp
    rw [multiply, ih _ hb2 hp2]
    have hbit : b % 2 = 0 ∨ b % 2 = 1 := Nat.mod_two_eq_zero_or_one b
    have he := Nat.mod_add_div b 2
    have htw : 2 * (a * (b / 2)) < 2 ^ w := by
      apply lt_of_le_of_lt (b := a * b) _ hp
      calc
        _ = a * (2 * (b / 2)) := by ring
        _ ≤ a * b := Nat.mul_le_mul_left a (by omega)
    rcases hbit with hbit | hbit
    · rw [hbit]
      simp only [zero_ne_one, ↓reduceIte]
      rw [add_spec _ _ _ _ (by positivity) htw]
      simp only [Bool.toNat_false]
      nlinarith
    · rw [hbit]
      simp only [↓reduceIte]
      rw [add_spec _ _ _ _ ha htw]
      simp only [Bool.toNat_false]
      nlinarith

def multiplyCounted (w : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _ => (0,1)
  | k + 1, a, b =>
    let p := multiplyCounted w k a (b / 2)
    let s := addCounted w false (if b % 2 = 1 then a else 0) (2 * p.1)
    (s.1, p.2 + s.2 + 8)

theorem multiplyCounted_spec (w k a b : ℕ) :
    multiplyCounted w k a b = (multiply w k a b, divisionTicks w k) := by
  induction k generalizing b with
  | zero => simp [multiplyCounted, multiply, divisionTicks]
  | succ k ih =>
    simp only [multiplyCounted, ih, addCounted_spec, multiply, divisionTicks]
    congr 1
    ring

theorem multiplicationTicks_quadratic (L : ℕ) :
    divisionTicks (2 * L + 1) L ≤ 42 * (L + 1) ^ 2 := by
  unfold divisionTicks subtractionTicks
  nlinarith

/-- Euclid using the verified binary long-divider, with a local unary work
list of 2L+1 cells. The proved halving bound ensures this list never truncates
an unfinished computation on L-bit inputs. -/
def gcdLoop (L : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, a, _ => (a,1)
  | fuel + 1, a, b =>
    if b = 0 then (a,1) else
      let d := divideCounted (L + 1) L a b
      let p := gcdLoop L fuel b d.1.2
      (p.1, p.2 + d.2 + 4)

theorem gcdLoop_spec (L fuel a b : ℕ) (ha : a < 2 ^ L) (hb : b < 2 ^ L)
    (hfuel : (euclid a b).2 ≤ fuel) :
    gcdLoop L fuel a b =
      ((euclid a b).1, (euclid a b).2 * (divisionTicks (L + 1) L + 4) + 1) := by
  induction fuel generalizing a b with
  | zero =>
    have hb0 : b = 0 := by
      by_contra hne
      rw [euclid, dif_neg hne] at hfuel
      dsimp only at hfuel
      omega
    simp [gcdLoop, euclid, hb0]
  | succ fuel ih =>
    by_cases hb0 : b = 0
    · simp [gcdLoop, euclid, hb0]
    have hbpos : 0 < b := Nat.pos_of_ne_zero hb0
    have hbw : 2 * b ≤ 2 ^ (L + 1) := by rw [pow_succ]; omega
    have hd := divide_eq_div_mod (L + 1) L a b ha hbpos hbw
    have hrem := Nat.mod_lt a hbpos
    have hf : (euclid b (a % b)).2 ≤ fuel := by
      rw [euclid, dif_neg hb0] at hfuel
      dsimp only at hfuel
      omega
    rw [gcdLoop, if_neg hb0, divideCounted_spec, hd]
    dsimp only
    rw [ih b (a % b) hb (hrem.trans hb) hf]
    conv_rhs => rw [euclid, dif_neg hb0]
    dsimp only
    congr 1
    ring

def gcdCounted (L a b : ℕ) : ℕ × ℕ := gcdLoop L (2 * L + 1) a b

theorem gcdCounted_spec (L a b : ℕ) (ha : a < 2 ^ L) (hb : b < 2 ^ L) :
    gcdCounted L a b =
      (Nat.gcd a b, (euclid a b).2 * (divisionTicks (L + 1) L + 4) + 1) := by
  unfold gcdCounted
  rw [gcdLoop_spec L _ a b ha hb (euclid_divisions_pow L a b hb), euclid_correct]

/-- Canonical magnitude normalization: a binary gcd and two binary divisions.
The numerator's sign is stored and handled separately by rational recipes. -/
def normalizeCounted (L a b : ℕ) : (ℕ × ℕ) × ℕ :=
  let g := gcdCounted L a b
  let p := divideCounted (L + 1) L a g.1
  let q := divideCounted (L + 1) L b g.1
  ((p.1.1,q.1.1), g.2 + p.2 + q.2 + 8)

theorem normalizeCounted_spec (L a b : ℕ) (ha : a < 2 ^ L) (hb : b < 2 ^ L)
    (hb0 : 0 < b) :
    normalizeCounted L a b = ((a / a.gcd b, b / a.gcd b),
      (euclid a b).2 * (divisionTicks (L + 1) L + 4) +
        2 * divisionTicks (L + 1) L + 9) := by
  have hgpos := Nat.gcd_pos_of_pos_right a hb0
  have hgb : a.gcd b ≤ b := Nat.gcd_le_right a hb0
  have hgw : 2 * a.gcd b ≤ 2 ^ (L + 1) := by rw [pow_succ]; omega
  simp only [normalizeCounted, gcdCounted_spec L a b ha hb, divideCounted_spec,
    divide_eq_div_mod (L + 1) L a _ ha hgpos hgw,
    divide_eq_div_mod (L + 1) L b _ hb hgpos hgw]
  congr 1
  ring

theorem normalizeCounted_value (L a b : ℕ) (ha : a < 2 ^ L) (hb : b < 2 ^ L)
    (hb0 : 0 < b) : (normalizeCounted L a b).1 = (a / a.gcd b, b / a.gcd b) := by
  rw [normalizeCounted_spec L a b ha hb hb0]

def normalizationTicks (L : ℕ) : ℕ :=
  (2 * L + 1) * (divisionTicks (L + 1) L + 4) +
    2 * divisionTicks (L + 1) L + 9

theorem normalizeCounted_cost (L a b : ℕ) (ha : a < 2 ^ L) (hb : b < 2 ^ L)
    (hb0 : 0 < b) : (normalizeCounted L a b).2 ≤ normalizationTicks L := by
  rw [normalizeCounted_spec L a b ha hb hb0]
  have h := Nat.mul_le_mul_right (divisionTicks (L + 1) L + 4)
    (euclid_divisions_pow L a b hb)
  unfold normalizationTicks
  omega

theorem normalizationTicks_bound (L : ℕ) : normalizationTicks L ≤ 100 * (L + 1) ^ 3 := by
  unfold normalizationTicks divisionTicks subtractionTicks
  nlinarith [sq_nonneg (L : ℤ)]

end OneBit.IntegerCost
