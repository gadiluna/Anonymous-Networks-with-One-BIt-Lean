import OneBit.RationalElimination
import OneBit.EliminationSize
import OneBit.EliminationPrefix

/-!
# Arithmetic expressions and a conservative rational bit-cost model

Rational primitives are charged 1024 times the fourth power of the combined
canonical numerator/denominator bit lengths plus one. This explicit model
accounts for schoolbook integer arithmetic and normalization; it is not a
claim about compiled machine instructions or elapsed wall time. The expression
trees below follow the actual uncached dot products in the elimination code.
-/
namespace OneBit.RationalCost

open scoped BigOperators
open OneBit.EliminationSize

def width (q : ℚ) : ℕ := q.num.natAbs.size + q.den.size

theorem width_le {q : ℚ} {B : ℕ} (h : Height q B) : width q ≤ 2 * B + 2 := by
  have hn := Nat.size_le_size h.1
  have hd := Nat.size_le_size h.2
  rw [Nat.size_pow] at hn hd
  unfold width
  omega

def primitiveCost (q r : ℚ) : ℕ := 1024 * (width q + width r + 1) ^ 4
def chargeBound (B : ℕ) : ℕ := 1024 * (4 * B + 5) ^ 4

theorem primitiveCost_le {q r : ℚ} {B : ℕ} (hq : Height q B) (hr : Height r B) :
    primitiveCost q r ≤ chargeBound B := by
  have hq' := width_le hq
  have hr' := width_le hr
  unfold primitiveCost chargeBound
  apply Nat.mul_le_mul_left 1024
  apply Nat.pow_le_pow_left
  omega

theorem chargeBound_pos (B : ℕ) : 0 < chargeBound B := by
  unfold chargeBound
  positivity

inductive Op where
  | add | sub | mul | div

def Op.eval : Op → ℚ → ℚ → ℚ
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .div => (· / ·)

inductive Expr where
  | atom : ℚ → Expr
  | bin : Op → Expr → Expr → Expr

def Expr.eval : Expr → ℚ
  | .atom q => q
  | .bin op a b => op.eval a.eval b.eval

def Expr.nodes : Expr → ℕ
  | .atom _ => 1
  | .bin _ a b => a.nodes + b.nodes + 1

def Expr.cost : Expr → ℕ
  | .atom _ => 1
  | .bin _ a b => a.cost + b.cost + primitiveCost a.eval b.eval

/-- Every intermediate rational value in the expression is bounded. -/
inductive Safe (B : ℕ) : Expr → Prop where
  | atom (q : ℚ) : Height q B → Safe B (.atom q)
  | bin (op : Op) (a b : Expr) : Safe B a → Safe B b →
      Height (op.eval a.eval b.eval) B → Safe B (.bin op a b)

theorem Safe.height {B : ℕ} {e : Expr} (h : Safe B e) : Height e.eval B := by
  cases h with
  | atom q hq => exact hq
  | bin op a b ha hb hv => exact hv

theorem Safe.mono {A B : ℕ} {e : Expr} (h : Safe A e) (hAB : A ≤ B) : Safe B e := by
  induction h with
  | atom q hq => exact .atom q (height_mono hq hAB)
  | bin op a b ha hb hv iha ihb => exact .bin op a b iha ihb (height_mono hv hAB)

theorem Safe.cost_le {B : ℕ} {e : Expr} (h : Safe B e) :
    e.cost ≤ e.nodes * chargeBound B := by
  induction h with
  | atom q hq =>
    simp only [Expr.cost, Expr.nodes, one_mul]
    exact chargeBound_pos B
  | bin op a b ha hb hv iha ihb =>
    have hc := primitiveCost_le ha.height hb.height
    simp only [Expr.cost, Expr.nodes]
    nlinarith

def sumExpr : List Expr → Expr
  | [] => .atom 0
  | e :: es => .bin .add e (sumExpr es)

theorem sumExpr_eval (es : List Expr) : (sumExpr es).eval = (es.map Expr.eval).sum := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [sumExpr, Expr.eval, Op.eval, ih]

theorem sumExpr_safe (es : List Expr) (B : ℕ) (hs : ∀ e ∈ es, Safe B e) :
    Safe (es.length * (B + 1)) (sumExpr es) := by
  induction es with
  | nil => exact .atom 0 (height_zero _)
  | cons e es ih =>
    have he := hs e List.mem_cons_self
    have ht := ih (fun f hf => hs f (List.mem_cons_of_mem e hf))
    have hout := height_add he.height ht.height
    apply Safe.bin
    · exact he.mono (by simp only [List.length_cons]; nlinarith)
    · exact ht.mono (by simp only [List.length_cons]; nlinarith)
    · change Height (e.eval + (sumExpr es).eval) ((es.length + 1) * (B + 1))
      convert hout using 1
      ring

theorem sumExpr_nodes (es : List Expr) :
    (sumExpr es).nodes = (es.map Expr.nodes).sum + es.length + 1 := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [sumExpr, Expr.nodes, List.map_cons, List.sum_cons,
      List.length_cons, ih]; omega

def dotExpr {m : ℕ} (a b : Fin m → ℚ) : Expr :=
  sumExpr (List.ofFn (fun i => .bin .mul (.atom (a i)) (.atom (b i))))

theorem dotExpr_eval {m : ℕ} (a b : Fin m → ℚ) : (dotExpr a b).eval = a ⬝ᵥ b := by
  simp [dotExpr, sumExpr_eval, Expr.eval, Op.eval, List.map_ofFn, List.sum_ofFn, dotProduct]

theorem dotExpr_nodes {m : ℕ} (a b : Fin m → ℚ) : (dotExpr a b).nodes = 4 * m + 1 := by
  simp [dotExpr, sumExpr_nodes, Expr.nodes, List.map_ofFn, List.sum_ofFn]
  omega

theorem dotExpr_safe {m A B : ℕ} (a b : Fin m → ℚ)
    (ha : ∀ i, Height (a i) A) (hb : ∀ i, Height (b i) B) :
    Safe (m * (A + B + 1)) (dotExpr a b) := by
  unfold dotExpr
  have h := sumExpr_safe (List.ofFn (fun i : Fin m =>
      Expr.bin .mul (.atom (a i)) (.atom (b i)))) (A + B) (by
    intro e he
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
    exact Safe.bin .mul _ _
      (.atom _ (height_mono (ha i) (by omega)))
      (.atom _ (height_mono (hb i) (by omega))) (height_mul (ha i) (hb i)))
  simpa only [List.length_ofFn] using h

def pivotExpr {m : ℕ} (s : RationalElimination.ElimState m) (a : Fin m → ℚ)
    (p j i : Fin m) : Expr :=
  .bin .sub (.atom (s.col j i))
    (.bin .mul (.bin .div (dotExpr a (s.col j)) (dotExpr a (s.col p))) (.atom (s.col p i)))

theorem pivotExpr_eval {m : ℕ} (s : RationalElimination.ElimState m) (a : Fin m → ℚ)
    (p j i : Fin m) : (pivotExpr s a p j i).eval =
      (RationalElimination.pivotStep s a p).col j i := by
  simp [pivotExpr, Expr.eval, Op.eval, dotExpr_eval, RationalElimination.pivotStep]

theorem pivotExpr_nodes {m : ℕ} (s : RationalElimination.ElimState m) (a : Fin m → ℚ)
    (p j i : Fin m) : (pivotExpr s a p j i).nodes = 8 * m + 7 := by
  simp only [pivotExpr, Expr.nodes, dotExpr_nodes]
  omega

def transientBits (m B S : ℕ) : ℕ := 2 * (m * (B + S + 1)) + 2 * S + 1

theorem pivotExpr_safe {m B S : ℕ} (s : RationalElimination.ElimState m) (a : Fin m → ℚ)
    (ha : ∀ i, Height (a i) B) (hs : ∀ j i, Height (s.col j i) S) (p j i : Fin m) :
    Safe (transientBits m B S) (pivotExpr s a p j i) := by
  let D := m * (B + S + 1)
  have hj : Safe D (dotExpr a (s.col j)) := dotExpr_safe a (s.col j) ha (hs j)
  have hp : Safe D (dotExpr a (s.col p)) := dotExpr_safe a (s.col p) ha (hs p)
  have hd : Safe (2 * D) (.bin .div (dotExpr a (s.col j)) (dotExpr a (s.col p))) := by
    refine Safe.bin .div _ _ (hj.mono (by omega)) (hp.mono (by omega)) ?_
    simpa only [two_mul, Op.eval] using height_div hj.height hp.height
  have hm : Safe (2 * D + S) (.bin .mul
      (.bin .div (dotExpr a (s.col j)) (dotExpr a (s.col p))) (.atom (s.col p i))) :=
    Safe.bin .mul _ _ (hd.mono (by omega))
      (.atom _ (height_mono (hs p i) (by omega))) (height_mul hd.height (hs p i))
  refine Safe.bin .sub _ _ (.atom _ (height_mono (hs j i) (by unfold transientBits; omega)))
    (hm.mono (by unfold transientBits; change 2 * D + S ≤ 2 * D + 2 * S + 1; omega)) ?_
  have hh := height_sub (hs j i) hm.height
  change Height (s.col j i - _) (transientBits m B S)
  convert hh using 1
  dsimp only [transientBits, D]
  ring

/-- A source-level evaluation of the materialized pivot entries. -/
def evaluatedPivot {m : ℕ} (s : RationalElimination.ElimState m) (a : Fin m → ℚ)
    (p : Fin m) : RationalElimination.ElimState m where
  free := s.free.erase p
  col j i := (pivotExpr s a p j i).eval

theorem evaluatedPivot_eq {m : ℕ} (s : RationalElimination.ElimState m)
    (a : Fin m → ℚ) (p : Fin m) :
    evaluatedPivot s a p = RationalElimination.pivotStep s a p := by
  unfold evaluatedPivot RationalElimination.pivotStep
  congr 1
  funext j i
  exact pivotExpr_eval s a p j i

/-- Conservative cost of both candidate scans and every evaluated matrix
entry. Dot products are not assumed cached. Control and index work is charged
separately by 128*(m+1)^3. -/
def stepCost {m : ℕ} (s : RationalElimination.ElimState m) (a : Fin m → ℚ) : ℕ :=
  2 * (∑ j ∈ s.free, (dotExpr a (s.col j)).cost) +
    (if hp : (RationalElimination.candidates s a).Nonempty then
      ∑ j : Fin m, ∑ i : Fin m,
        (pivotExpr s a ((RationalElimination.candidates s a).min' hp) j i).cost
    else 0) + (128 * (m + 1)^3)

def stepNodes (m : ℕ) : ℕ :=
  2 * m * (4 * m + 1) + m * m * (8 * m + 7) + (128 * (m + 1)^3)

theorem stepCost_le {m B S : ℕ} (s : RationalElimination.ElimState m) (a : Fin m → ℚ)
    (ha : ∀ i, Height (a i) B) (hs : ∀ j i, Height (s.col j i) S) :
    stepCost s a ≤ stepNodes m * chargeBound (transientBits m B S) := by
  let P := transientBits m B S
  let C := chargeBound P
  have hC : 1 ≤ C := chargeBound_pos P
  have hd : ∀ j, (dotExpr a (s.col j)).cost ≤ (4*m+1)*C := by
    intro j
    have hsafe := (dotExpr_safe a (s.col j) ha (hs j)).mono
      (show m*(B+S+1) ≤ P by dsimp [P, transientBits]; omega)
    simpa only [dotExpr_nodes] using hsafe.cost_le
  have hsum : (∑ j ∈ s.free, (dotExpr a (s.col j)).cost) ≤ m*((4*m+1)*C) := by
    calc
      _ ≤ ∑ j ∈ s.free, (4*m+1)*C := Finset.sum_le_sum (fun j _ => hd j)
      _ = s.free.card * ((4*m+1)*C) := by simp
      _ ≤ m * ((4*m+1)*C) := by
        have hc : s.free.card ≤ m := by simpa using s.free.card_le_univ
        exact Nat.mul_le_mul_right _ hc
  have hpivot : ∀ p : Fin m, (∑ j : Fin m, ∑ i : Fin m,
      (pivotExpr s a p j i).cost) ≤ m*m*((8*m+7)*C) := by
    intro p
    calc
      _ ≤ ∑ j : Fin m, ∑ i : Fin m, (8*m+7)*C := by
        apply Finset.sum_le_sum
        intro j _
        apply Finset.sum_le_sum
        intro i _
        simpa only [pivotExpr_nodes] using (pivotExpr_safe s a ha hs p j i).cost_le
      _ = m*m*((8*m+7)*C) := by simp; ring
  have hcontrol := Nat.mul_le_mul_left ((128 * (m+1)^3)) hC
  unfold stepCost stepNodes
  change _ ≤ (2*m*(4*m+1) + m*m*(8*m+7) + (128 * (m+1)^3))*C
  split_ifs with hp
  · have hh := hpivot ((RationalElimination.candidates s a).min' hp)
    nlinarith
  · have hnonneg : 0 ≤ m*m*(8*m+7)*C := Nat.zero_le _
    nlinarith

/-- Instrumented prefix execution follows the actual elimination transition
and accumulates its source-level bit cost. -/
def meteredPrefix {m r : ℕ} (rows : Fin r → RationalElimination.Row m) :
    ℕ → RationalElimination.ElimState m × ℕ
  | 0 => (RationalElimination.initial m, 0)
  | k+1 =>
    let prior := meteredPrefix rows k
    if hk : k < r then
      (RationalElimination.step prior.1 (rows ⟨k,hk⟩),
        prior.2 + stepCost prior.1 (rows ⟨k,hk⟩))
    else prior

theorem meteredPrefix_value {m r : ℕ} (rows : Fin r → RationalElimination.Row m)
    (k : ℕ) (hk : k ≤ r) :
    (meteredPrefix rows k).1 = RationalElimination.prefixState rows k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hkr : k < r := by omega
    simp only [meteredPrefix, dif_pos hkr]
    rw [RationalElimination.prefixState_successor rows k hkr, ih (by omega)]

theorem meteredPrefix_cost {m r : ℕ} (rows : Fin r → RationalElimination.Row m)
    (hindep : LinearIndependent ℚ rows) (B : ℕ)
    (hnum : ∀ k i, (rows k i).num.natAbs ≤ 2^B)
    (hden : ∀ k i, (rows k i).den ≤ 2^B) (k : ℕ) (hk : k ≤ r) :
    (meteredPrefix rows k).2 ≤ k * stepNodes m *
      chargeBound (transientBits m B (RationalElimination.storedBits m B)) := by
  induction k with
  | zero => simp [meteredPrefix]
  | succ k ih =>
    have hkr : k < r := by omega
    have hprev := ih (by omega)
    have hstep := stepCost_le (RationalElimination.prefixState rows k) (rows ⟨k,hkr⟩)
      (fun i => And.intro (hnum ⟨k,hkr⟩ i) (hden ⟨k,hkr⟩ i))
      (RationalElimination.prefix_entry_size rows hindep B hnum hden k (by omega))
    simp only [meteredPrefix, dif_pos hkr]
    rw [meteredPrefix_value rows k (by omega)]
    nlinarith

/-- Every actual elimination stage has polynomial bit cost. All intermediate
operand bounds are derived from the input bit bound and independence. -/
theorem elimination_polynomial_cost {m r : ℕ} (rows : Fin r → RationalElimination.Row m)
    (hindep : LinearIndependent ℚ rows) (B : ℕ)
    (hnum : ∀ k i, (rows k i).num.natAbs ≤ 2^B)
    (hden : ∀ k i, (rows k i).den ≤ 2^B) :
    (meteredPrefix rows r).1 = RationalElimination.matrixState rows ∧
    (meteredPrefix rows r).2 ≤ r * stepNodes m *
      chargeBound (transientBits m B (RationalElimination.storedBits m B)) := by
  refine ⟨?_, meteredPrefix_cost rows hindep B hnum hden r le_rfl⟩
  rw [meteredPrefix_value rows r le_rfl]
  unfold RationalElimination.prefixState RationalElimination.matrixState
  congr 1
  exact List.take_of_length_le (by simp)

theorem progressWitness_height {m r : ℕ} (rows : Fin r → RationalElimination.Row m)
    (hindep : LinearIndependent ℚ rows) (B : ℕ)
    (hnum : ∀ k i, (rows k i).num.natAbs ≤ 2^B)
    (hden : ∀ k i, (rows k i).den ≤ 2^B) (i : Fin m) :
    Height (RationalElimination.progressWitness rows i)
      (RationalElimination.storedBits m B) := by
  unfold RationalElimination.progressWitness
  split_ifs with h
  · exact RationalElimination.stored_entry_size rows hindep B hnum hden _ i
  · exact height_zero _

/-- Arithmetic syntax for exact normalization. Charging the sum separately
for each coordinate is conservative even for the cached implementation. -/
def normalizedExpr {m : ℕ} (q : Fin m → ℚ) (i : Fin m) : Expr :=
  .bin .div (.atom (q i)) (sumExpr (List.ofFn (fun j => .atom (q j))))

theorem normalizedExpr_eval {m r : ℕ} (rows : Fin r → RationalElimination.Row m)
    (i : Fin m) : (normalizedExpr (RationalElimination.progressWitness rows) i).eval =
      RationalElimination.normalizedSolution rows i := by
  simp [normalizedExpr, Expr.eval, Op.eval, sumExpr_eval, List.map_ofFn,
    List.sum_ofFn, RationalElimination.normalizedSolution]

theorem normalizedExpr_nodes {m : ℕ} (q : Fin m → ℚ) (i : Fin m) :
    (normalizedExpr q i).nodes = 2*m+3 := by
  simp [normalizedExpr, Expr.nodes, sumExpr_nodes, List.map_ofFn, List.sum_ofFn]
  omega

theorem normalizedExpr_safe {m B S : ℕ} (q : Fin m → ℚ) (hq : ∀ i, Height (q i) S)
    (i : Fin m) : Safe (transientBits m B S) (normalizedExpr q i) := by
  have ht : Safe (m*(S+1)) (sumExpr (List.ofFn (fun j => Expr.atom (q j)))) := by
    have h := sumExpr_safe (List.ofFn (fun j => Expr.atom (q j))) S (by
      intro e he
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
      exact .atom _ (hq j))
    simpa only [List.length_ofFn] using h
  have hmul : m*(S+1) ≤ m*(B+S+1) := Nat.mul_le_mul_left m (by omega)
  have hS : S ≤ transientBits m B S := by unfold transientBits; omega
  have hT : m*(S+1) ≤ transientBits m B S := by unfold transientBits; omega
  have hST : S+m*(S+1) ≤ transientBits m B S := by unfold transientBits; omega
  exact Safe.bin .div _ _ (.atom _ (height_mono (hq i) hS)) (ht.mono hT)
    (height_mono (height_div (hq i) ht.height) hST)

/-- A sign test is charged a full rational primitive, which also covers
reading the canonical numerator sign. The polynomial control term covers
the finite free-coordinate scan and array indexing. -/
def witnessScanCost {m r : ℕ} (rows : Fin r → RationalElimination.Row m) : ℕ :=
  (128 * (m+1)^3) + ∑ i : Fin m, primitiveCost (RationalElimination.progressWitness rows i) 0

def normalizationCost {m r : ℕ} (rows : Fin r → RationalElimination.Row m) : ℕ :=
  (∑ i : Fin m, (normalizedExpr (RationalElimination.progressWitness rows) i).cost) +
    (128 * (m+1)^3)

theorem output_cost_le {m r : ℕ} (rows : Fin r → RationalElimination.Row m)
    (hindep : LinearIndependent ℚ rows) (B : ℕ)
    (hnum : ∀ k i, (rows k i).num.natAbs ≤ 2^B)
    (hden : ∀ k i, (rows k i).den ≤ 2^B) :
    witnessScanCost rows + normalizationCost rows ≤
      (256*(m+1)^3+m+m*(2*m+3))*
        chargeBound (transientBits m B (RationalElimination.storedBits m B)) := by
  let S := RationalElimination.storedBits m B
  let P := transientBits m B S
  let C := chargeBound P
  have hq : ∀ i, Height (RationalElimination.progressWitness rows i) S :=
    progressWitness_height rows hindep B hnum hden
  have hSP : S ≤ P := by dsimp [P, transientBits]; omega
  have hscan : (∑ i : Fin m,
      primitiveCost (RationalElimination.progressWitness rows i) 0) ≤ m*C := by
    calc
      _ ≤ ∑ _i : Fin m, C := Finset.sum_le_sum (fun i _ =>
        primitiveCost_le (height_mono (hq i) hSP) (height_zero P))
      _ = m*C := by simp
  have hnorm : (∑ i : Fin m,
      (normalizedExpr (RationalElimination.progressWitness rows) i).cost) ≤ m*(2*m+3)*C := by
    calc
      _ ≤ ∑ _i : Fin m, (2*m+3)*C := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [normalizedExpr_nodes] using (normalizedExpr_safe (B := B) _ hq i).cost_le
      _ = m*(2*m+3)*C := by simp; ring
  have hcontrol := Nat.mul_le_mul_left ((128 * (m+1)^3)) (chargeBound_pos P)
  unfold witnessScanCost normalizationCost
  change _ ≤ (256*(m+1)^3+m+m*(2*m+3))*C
  nlinarith

def totalLocalCost {m r : ℕ} (rows : Fin r → RationalElimination.Row m) : ℕ :=
  (meteredPrefix rows r).2 + witnessScanCost rows + normalizationCost rows

/-- Explicit polynomial for deterministic witness selection and exact solving,
including every elimination prefix and all normalization intermediates. -/
theorem solver_polynomial_cost {m r : ℕ} (rows : Fin r → RationalElimination.Row m)
    (hindep : LinearIndependent ℚ rows) (B : ℕ)
    (hnum : ∀ k i, (rows k i).num.natAbs ≤ 2^B)
    (hden : ∀ k i, (rows k i).den ≤ 2^B) :
    totalLocalCost rows ≤
      (r*stepNodes m+256*(m+1)^3+m+m*(2*m+3))*
        chargeBound (transientBits m B (RationalElimination.storedBits m B)) := by
  have he := (elimination_polynomial_cost rows hindep B hnum hden).2
  have ho := output_cost_le rows hindep B hnum hden
  unfold totalLocalCost
  nlinarith

end OneBit.RationalCost
