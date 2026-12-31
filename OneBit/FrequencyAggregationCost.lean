import OneBit.FrequencyLocalCost
import OneBit.IntegerCost

/-!
# Cost of regrouping normalized class weights by original input

The arithmetic expression below conservatively adds one term per class for
every supported input. Origin equality tests use two counted binary ripple
comparisons. This cost is separate from the solver-call tally.
-/
namespace OneBit.FrequencyAggregationCost

open scoped BigOperators
open OneBit.FrequencyState OneBit.FrequencyRowBits OneBit.RationalCost

/-- Return the sum for one original input; zero terms allow a fixed scan. -/
def aggregateExpr {m : ℕ} (origin : Fin m → ℕ) (q : Fin m → ℚ) (w : ℕ) : Expr :=
  sumExpr (List.ofFn (fun j => .atom (if origin j = w then q j else 0)))

theorem aggregateExpr_eval {m : ℕ} (origin : Fin m → ℕ) (q : Fin m → ℚ) (w : ℕ) :
    (aggregateExpr origin q w).eval = ∑ j ∈ Finset.univ.filter (fun j => origin j = w), q j := by
  simp [aggregateExpr, sumExpr_eval, Expr.eval, List.map_ofFn, List.sum_ofFn, Finset.sum_filter]

theorem aggregateExpr_nodes {m : ℕ} (origin : Fin m → ℕ) (q : Fin m → ℚ) (w : ℕ) :
    (aggregateExpr origin q w).nodes = 2*m+1 := by
  simp [aggregateExpr, sumExpr_nodes, Expr.nodes, List.map_ofFn, List.sum_ofFn]
  omega

theorem aggregateExpr_safe {m H : ℕ} (origin : Fin m → ℕ) (q : Fin m → ℚ)
    (hq : ∀ j, EliminationSize.Height (q j) H) (w : ℕ) :
    Safe (m*(H+1)) (aggregateExpr origin q w) := by
  have hh := sumExpr_safe (List.ofFn (fun j : Fin m =>
      Expr.atom (if origin j = w then q j else 0))) H (by
    intro e he
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
    apply Safe.atom
    split_ifs
    · exact hq j
    · exact EliminationSize.height_zero _)
  simpa only [List.length_ofFn, aggregateExpr] using hh

def aggregationCost {m : ℕ} (origin : Fin m → ℕ) (q : Fin m → ℚ) : ℕ :=
  ∑ w ∈ Finset.univ.image origin, (aggregateExpr origin q w).cost

theorem aggregationCost_le {m H : ℕ} (origin : Fin m → ℕ) (q : Fin m → ℚ)
    (hq : ∀ j, EliminationSize.Height (q j) H) :
    aggregationCost origin q ≤ m*(2*m+1)*chargeBound (m*(H+1)) := by
  have hcard : (Finset.univ.image origin).card ≤ m := by
    simpa using (Finset.card_image_le (s := Finset.univ) (f := origin))
  calc
    _ ≤ ∑ _w ∈ Finset.univ.image origin, (2*m+1)*chargeBound (m*(H+1)) := by
      apply Finset.sum_le_sum
      intro w hw
      simpa only [aggregateExpr_nodes] using (aggregateExpr_safe origin q hq w).cost_le
    _ = (Finset.univ.image origin).card * ((2*m+1)*chargeBound (m*(H+1))) := by simp
    _ ≤ m*((2*m+1)*chargeBound (m*(H+1))) := Nat.mul_le_mul_right _ hcard
    _ = _ := by ring

variable {V : Type*} [Fintype V]

omit [Fintype V] in
theorem aggregateExpr_output (s : Config V) (w : ℕ) :
    (aggregateExpr s.origin (RationalElimination.normalizedSolution s.rows) w).eval =
      InputFrequencyExecution.output s w := aggregateExpr_eval _ _ _

theorem configured_aggregation_cost (input : V → ℕ) (s : Config V) (hs : Valid input s)
    (hrows : IntegerRows s (Fintype.card V)) :
    aggregationCost s.origin (RationalElimination.normalizedSolution s.rows) ≤
      s.m*(2*s.m+1)*chargeBound (s.m*(transientBits s.m (inputBits (Fintype.card V))
        (RationalElimination.storedBits s.m (inputBits (Fintype.card V)))+1)) := by
  let B := inputBits (Fintype.card V)
  let H := RationalElimination.storedBits s.m B
  have hq : ∀ j, EliminationSize.Height (RationalElimination.progressWitness s.rows j) H :=
    progressWitness_height s.rows (rational_independent input s hs) B
      (fun k j => (input_height s _ hrows k j).1)
      (fun k j => (input_height s _ hrows k j).2)
  apply aggregationCost_le
  intro j
  rw [← normalizedExpr_eval]
  exact (normalizedExpr_safe (B := B) _ hq j).height

/-- A binary equality test: neither strict comparison may succeed. -/
def equalCounted (a b : ℕ) : Bool × ℕ :=
  let L := max a.size b.size
  let p := IntegerCost.subtractCounted L false a b
  let q := IntegerCost.subtractCounted L false b a
  (!(p.1.2 || q.1.2), p.2 + q.2 + 2)

theorem equalCounted_value (a b : ℕ) : (equalCounted a b).1 = decide (a = b) := by
  let L := max a.size b.size
  have ha : a < 2^L := (Nat.lt_size_self a).trans_le
    (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hb : b < 2^L := (Nat.lt_size_self b).trans_le
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  have hab := IntegerCost.subtract_compare L a b ha hb
  have hba := IntegerCost.subtract_compare L b a hb ha
  simp only [equalCounted, IntegerCost.subtractCounted_spec]
  change (!((IntegerCost.subtract L false a b).2 ||
    (IntegerCost.subtract L false b a).2)) = decide (a = b)
  by_cases he : a = b
  · subst b
    have hh : (IntegerCost.subtract L false a a).2 = false :=
      Bool.eq_false_iff.mpr (fun h => Nat.lt_irrefl _ (hab.mp h))
    simp [hh]
  · rcases lt_or_gt_of_ne he with hlt | hlt
    · rw [hab.mpr hlt]
      simp [he]
    · rw [hba.mpr hlt]
      simp [he]

theorem equalCounted_cost (a b : ℕ) :
    (equalCounted a b).2 = 32 * max a.size b.size + 4 := by
  simp [equalCounted, IntegerCost.subtractCounted_spec, IntegerCost.subtractionTicks]
  omega

def originComparisonCost {m : ℕ} (origin : Fin m → ℕ) : ℕ :=
  ∑ w ∈ Finset.univ.image origin, ∑ j, (equalCounted (origin j) w).2

theorem originComparisonCost_le {m : ℕ} (origin : Fin m → ℕ) (N : ℕ)
    (hN : ∀ j, origin j ≤ N) :
    originComparisonCost origin ≤ m*m*(32*N.size+4) := by
  have hcard : (Finset.univ.image origin).card ≤ m := by
    simpa using (Finset.card_image_le (s := Finset.univ) (f := origin))
  calc
    _ ≤ ∑ _w ∈ Finset.univ.image origin, ∑ _j : Fin m, (32*N.size+4) := by
      unfold originComparisonCost
      apply Finset.sum_le_sum
      intro w hw
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hw
      apply Finset.sum_le_sum
      intro j hj
      rw [equalCounted_cost]
      have hh : max (origin j).size (origin k).size ≤ N.size :=
        max_le (Nat.size_le_size (hN j)) (Nat.size_le_size (hN k))
      omega
    _ = (Finset.univ.image origin).card * (m*(32*N.size+4)) := by simp
    _ ≤ m*(m*(32*N.size+4)) := Nat.mul_le_mul_right _ hcard
    _ = _ := by ring

theorem configured_originComparison_cost (input : V → ℕ) (s : Config V)
    (hs : Valid input s) (N : ℕ) (hN : ∀ v, input v ≤ N) :
    originComparisonCost s.origin ≤ s.m*s.m*(32*N.size+4) := by
  apply originComparisonCost_le
  intro j
  obtain ⟨v, rfl⟩ := hs.compact j
  rw [hs.origins]
  exact hN v

end OneBit.FrequencyAggregationCost

