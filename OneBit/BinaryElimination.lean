import OneBit.RationalCost
import OneBit.ArrayControlCost

/-!
# Counted arithmetic evaluator and materialized elimination

The primitive implementation is supplied explicitly. Value and cost
refinement compose through every expression and matrix step; the concrete
binary primitive implementation instantiates this interface in the final
bridge. Inputs are arrays of already represented canonical rationals.
-/
namespace OneBit.BinaryElimination

open scoped BigOperators
open OneBit.RationalCost OneBit.RationalElimination

abbrev Primitive := Op → ℚ → ℚ → ℚ × ℕ

def evaluate (primitive : Primitive) : Expr → ℚ × ℕ
  | .atom q => (q, 1)
  | .bin op a b =>
    let x := evaluate primitive a
    let y := evaluate primitive b
    let z := primitive op x.1 y.1
    (z.1, x.2 + y.2 + z.2)

theorem evaluate_value (primitive : Primitive)
    (hv : ∀ op q r, (primitive op q r).1 = op.eval q r) (e : Expr) :
    (evaluate primitive e).1 = e.eval := by
  induction e with
  | atom q => rfl
  | bin op a b ha hb => simp only [evaluate, hv, ha, hb, Expr.eval]

theorem evaluate_cost (primitive : Primitive)
    (hv : ∀ op q r, (primitive op q r).1 = op.eval q r)
    (hc : ∀ op q r, (primitive op q r).2 ≤ primitiveCost q r) (e : Expr) :
    (evaluate primitive e).2 ≤ e.cost := by
  induction e with
  | atom q => exact le_rfl
  | bin op a b ha hb =>
    have hz := hc op (evaluate primitive a).1 (evaluate primitive b).1
    rw [evaluate_value primitive hv a, evaluate_value primitive hv b] at hz
    simp only [evaluate, Expr.cost, evaluate_value primitive hv]
    omega

def computedCandidates (primitive : Primitive) {m : ℕ} (s : ElimState m) (a : Row m) :
    Finset (Fin m) :=
  s.free.filter (fun j => (evaluate primitive (dotExpr a (s.col j))).1 ≠ 0)

theorem computedCandidates_eq (primitive : Primitive)
    (hv : ∀ op q r, (primitive op q r).1 = op.eval q r)
    {m : ℕ} (s : ElimState m) (a : Row m) :
    computedCandidates primitive s a = candidates s a := by
  simp only [computedCandidates, evaluate_value primitive hv, dotExpr_eval, candidates]

def samples (primitive : Primitive) {m : ℕ} (s : ElimState m) (a : Row m) :
    Vector (ℚ × ℕ) m :=
  Vector.ofFn (fun j => if j ∈ s.free then evaluate primitive (dotExpr a (s.col j)) else (0,0))

theorem samples_filter (primitive : Primitive) {m : ℕ} (s : ElimState m) (a : Row m) :
    s.free.filter (fun j => ((samples primitive s a).get j).1 ≠ 0) =
      computedCandidates primitive s a := by
  ext j
  by_cases hj : j ∈ s.free <;> simp [samples, computedCandidates, hj]

theorem samples_cost (primitive : Primitive) {m : ℕ} (s : ElimState m) (a : Row m) :
    (∑ j ∈ s.free, ((samples primitive s a).get j).2) =
      ∑ j ∈ s.free, (evaluate primitive (dotExpr a (s.col j))).2 := by
  apply Finset.sum_congr rfl
  intro j hj
  simp [samples, hj]

/-- Entries are obtained from the actual counted evaluator and stored eagerly. -/
def computedPivot (primitive : Primitive) {m : ℕ} (s : ElimState m)
    (a : Row m) (p : Fin m) : ElimState m × ℕ :=
  let data := Vector.ofFn (fun j => Vector.ofFn
    (fun i => evaluate primitive (pivotExpr s a p j i)))
  ({ free := s.free.erase p, col := fun j i => ((data.get j).get i).1 },
    ∑ j : Fin m, ∑ i : Fin m, ((data.get j).get i).2)

theorem computedPivot_eq (primitive : Primitive)
    (hv : ∀ op q r, (primitive op q r).1 = op.eval q r)
    {m : ℕ} (s : ElimState m) (a : Row m) (p : Fin m) :
    (computedPivot primitive s a p).1 = pivotStep s a p := by
  simp only [computedPivot, Vector.get_ofFn, evaluate_value primitive hv, pivotExpr_eval]
  rfl

/-- The transition consumes the primitive results; it does not call the
unmetered rational step to obtain its next matrix. The second candidate
scan is a conservative allowance. Array/control work follows stepCost. -/
def step (primitive : Primitive) {m : ℕ} (s : ElimState m) (a : Row m) : ElimState m × ℕ :=
  let data := samples primitive s a
  let scan := 2 * ∑ j ∈ s.free, (data.get j).2
  let cs := s.free.filter (fun j => (data.get j).1 ≠ 0)
  if hp : cs.Nonempty then
    let p := cs.min' hp
    let result := computedPivot primitive s a p
    (result.1, scan + result.2 + ArrayControlCost.stepTicks m)
  else (materialize s, scan + ArrayControlCost.stepTicks m)

theorem step_value (primitive : Primitive)
    (hv : ∀ op q r, (primitive op q r).1 = op.eval q r)
    {m : ℕ} (s : ElimState m) (a : Row m) :
    (step primitive s a).1 = RationalElimination.step s a := by
  simp only [step, samples_filter, computedCandidates_eq primitive hv, RationalElimination.step, materialize_eq]
  split_ifs with hp
  · exact computedPivot_eq primitive hv s a _
  · rfl

theorem step_cost (primitive : Primitive)
    (hv : ∀ op q r, (primitive op q r).1 = op.eval q r)
    (hc : ∀ op q r, (primitive op q r).2 ≤ primitiveCost q r)
    {m : ℕ} (s : ElimState m) (a : Row m) :
    (step primitive s a).2 ≤ stepCost s a := by
  have hscan : (∑ j ∈ s.free, (evaluate primitive (dotExpr a (s.col j))).2) ≤
      ∑ j ∈ s.free, (dotExpr a (s.col j)).cost :=
    Finset.sum_le_sum (fun _ _ => evaluate_cost primitive hv hc _)
  have hpivot : ∀ p : Fin m,
      (∑ j : Fin m, ∑ i : Fin m, (evaluate primitive (pivotExpr s a p j i)).2) ≤
        ∑ j : Fin m, ∑ i : Fin m, (pivotExpr s a p j i).cost := by
    intro p
    exact Finset.sum_le_sum (fun _ _ =>
      Finset.sum_le_sum (fun _ _ => evaluate_cost primitive hv hc _))
  have hcontrol := ArrayControlCost.stepTicks_bound m
  simp only [step, samples_filter, samples_cost, computedCandidates_eq primitive hv, stepCost, computedPivot, Vector.get_ofFn]
  split_ifs with hp
  · have hh := hpivot ((candidates s a).min' hp)
    omega
  · omega

def runPrefix (primitive : Primitive) {m r : ℕ} (rows : Fin r → Row m) :
    ℕ → ElimState m × ℕ
  | 0 => (initial m, 0)
  | k+1 =>
    let prior := runPrefix primitive rows k
    if hk : k < r then
      let next := step primitive prior.1 (rows ⟨k,hk⟩)
      (next.1, prior.2 + next.2)
    else prior

theorem prefix_refines (primitive : Primitive)
    (hv : ∀ op q r, (primitive op q r).1 = op.eval q r)
    (hc : ∀ op q r, (primitive op q r).2 ≤ primitiveCost q r)
    {m r : ℕ} (rows : Fin r → Row m) (k : ℕ) :
    (runPrefix primitive rows k).1 = (meteredPrefix rows k).1 ∧
      (runPrefix primitive rows k).2 ≤ (meteredPrefix rows k).2 := by
  induction k with
  | zero => exact ⟨rfl, le_rfl⟩
  | succ k ih =>
    simp only [runPrefix, meteredPrefix]
    split_ifs with hk
    · constructor
      · rw [step_value primitive hv, ih.1]
      · have hs := step_cost primitive hv hc (runPrefix primitive rows k).1 (rows ⟨k,hk⟩)
        rw [ih.1] at hs ⊢
        omega
    · exact ih

/-- All generated matrix values and the complete runPrefix cost come from
the counted primitive evaluator. -/
theorem elimination_refines (primitive : Primitive)
    (hv : ∀ op q r, (primitive op q r).1 = op.eval q r)
    (hc : ∀ op q r, (primitive op q r).2 ≤ primitiveCost q r)
    {m r : ℕ} (rows : Fin r → Row m) (hindep : LinearIndependent ℚ rows) (B : ℕ)
    (hnum : ∀ k i, (rows k i).num.natAbs ≤ 2^B)
    (hden : ∀ k i, (rows k i).den ≤ 2^B) :
    (runPrefix primitive rows r).1 = matrixState rows ∧
      (runPrefix primitive rows r).2 ≤ r * stepNodes m *
        chargeBound (transientBits m B (storedBits m B)) := by
  have hp := prefix_refines primitive hv hc rows r
  have he := elimination_polynomial_cost rows hindep B hnum hden
  exact ⟨hp.1.trans he.1, hp.2.trans he.2⟩

def readWitness {m : ℕ} (s : ElimState m) : Row m :=
  if h : s.free.Nonempty then s.col (s.free.min' h) else 0

structure Result (m : ℕ) where
  selected : Finset (Fin m)
  solution : Row m
  cost : ℕ

/-- Normalize the computed witness with counted primitives and store all
results. Control charges include matrix initialization, scans and indexing.
Reading an immutable canonical rational is a reference access, not a copy. -/
def finish (primitive : Primitive) {m : ℕ} (s : ElimState m) : Result m :=
  let q := readWitness s
  let data := Vector.ofFn (fun i => evaluate primitive (normalizedExpr q i))
  { selected := Finset.univ.filter (fun i => 0 < q i)
    solution := fun i => (data.get i).1
    cost := ArrayControlCost.finishTicks m + m +
      (∑ i : Fin m, (data.get i).2) }

theorem finish_value (primitive : Primitive)
    (hv : ∀ op q r, (primitive op q r).1 = op.eval q r)
    {m r : ℕ} (rows : Fin r → Row m) :
    (finish primitive (matrixState rows)).selected = chooseProgressSet rows ∧
      (finish primitive (matrixState rows)).solution = normalizedSolution rows := by
  constructor
  · rfl
  · funext i
    simp only [finish, Vector.get_ofFn, evaluate_value primitive hv]
    exact normalizedExpr_eval rows i

theorem finish_cost (primitive : Primitive)
    (hv : ∀ op q r, (primitive op q r).1 = op.eval q r)
    (hc : ∀ op q r, (primitive op q r).2 ≤ primitiveCost q r)
    {m r : ℕ} (rows : Fin r → Row m) :
    (finish primitive (matrixState rows)).cost ≤ witnessScanCost rows + normalizationCost rows := by
  have h : (∑ i : Fin m,
      (evaluate primitive (normalizedExpr (progressWitness rows) i)).2) ≤
        ∑ i : Fin m, (normalizedExpr (progressWitness rows) i).cost :=
    Finset.sum_le_sum (fun _ _ => evaluate_cost primitive hv hc _)
  have hsign : m ≤ ∑ i : Fin m, primitiveCost (progressWitness rows i) 0 := by
    calc
      m = ∑ _i : Fin m, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun i _ => Nat.succ_le_of_lt (by
        unfold primitiveCost
        positivity))
  have hcontrol := ArrayControlCost.finishTicks_bound m
  simp only [finish, Vector.get_ofFn, witnessScanCost, normalizationCost]
  change ArrayControlCost.finishTicks m + m +
    (∑ i : Fin m, (evaluate primitive (normalizedExpr (progressWitness rows) i)).2) ≤ _
  omega

def solve (primitive : Primitive) {m r : ℕ} (rows : Fin r → Row m) : Result m :=
  let p := runPrefix primitive rows r
  let result := finish primitive p.1
  { result with cost := p.2 + result.cost }

/-- The complete counted solver has exactly the selected set and normalized
solution of the verified rational implementation. -/
theorem solve_refines (primitive : Primitive)
    (hv : ∀ op q r, (primitive op q r).1 = op.eval q r)
    (hc : ∀ op q r, (primitive op q r).2 ≤ primitiveCost q r)
    {m r : ℕ} (rows : Fin r → Row m) :
    (solve primitive rows).selected = chooseProgressSet rows ∧
      (solve primitive rows).solution = normalizedSolution rows ∧
      (solve primitive rows).cost ≤ totalLocalCost rows := by
  have hp := prefix_refines primitive hv hc rows r
  have hm : (meteredPrefix rows r).1 = matrixState rows := by
    rw [meteredPrefix_value rows r le_rfl]
    unfold RationalElimination.prefixState matrixState
    congr 1
    exact List.take_of_length_le (by simp)
  have hvp := hp.1.trans hm
  have hfv := finish_value primitive hv rows
  have hfc := finish_cost primitive hv hc rows
  simp only [solve, hvp]
  refine ⟨hfv.1, hfv.2, ?_⟩
  unfold totalLocalCost
  omega

/-- Polynomial cost of actual evaluator-produced matrix and output values. -/
theorem solve_polynomial_cost (primitive : Primitive)
    (hv : ∀ op q r, (primitive op q r).1 = op.eval q r)
    (hc : ∀ op q r, (primitive op q r).2 ≤ primitiveCost q r)
    {m r : ℕ} (rows : Fin r → Row m) (hindep : LinearIndependent ℚ rows) (B : ℕ)
    (hnum : ∀ k i, (rows k i).num.natAbs ≤ 2^B)
    (hden : ∀ k i, (rows k i).den ≤ 2^B) :
    (solve primitive rows).cost ≤
      (r*stepNodes m+256*(m+1)^3+m+m*(2*m+3))*
        chargeBound (transientBits m B (storedBits m B)) :=
  (solve_refines primitive hv hc rows).2.2.trans
    (solver_polynomial_cost rows hindep B hnum hden)

end OneBit.BinaryElimination
