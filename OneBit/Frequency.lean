import OneBit.Algebra

/-!
# Input-frequency correctness at termination

This module composes the verified linear algebra with actual finite agent
partitions. Each current label has an original input, and that origin
agrees with the input of every agent carrying the label. Under the explicit
final rank, constraint validity, and normalization hypotheses, aggregating
the solution by origin yields the exact input frequencies.

This is an output-correctness theorem at termination. It does not model
the distributed scheduler or the implementation of Gaussian elimination.
-/

namespace OneBit.Frequency

open scoped BigOperators
open OneBit.Algebra

variable {V I Input : Type*} [Fintype V] [Fintype I] [DecidableEq I]

/-- The real-valued size of an actual class of agents. -/
def classMass (label : V → I) : I → ℝ :=
  parentMass label (fun _ => 1)

omit [Fintype I] in
/-- The mass definition counts precisely the agents in each class. -/
theorem classMass_eq_card (label : V → I) (i : I) :
    classMass label i = ((Finset.univ.filter (fun v => label v = i)).card : ℝ) := by
  simp [classMass, parentMass]

/-- The current classes partition the entire finite population, including
when some unused labels are retained in the ambient index type. -/
theorem sum_classMass (label : V → I) :
    (∑ i, classMass label i) = (Fintype.card V : ℝ) := by
  have hh := lift_dot_parentMass label (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
  simpa [classMass, dotProduct] using hh.symm

/-- Regrouping class sizes by their recorded original inputs counts exactly
the agents that initially held that input. -/
theorem classMass_by_origin [DecidableEq Input]
    (label : V → I) (origin : I → Input) (input : V → Input)
    (horigin : ∀ v, origin (label v) = input v) (w : Input) :
    (∑ i ∈ Finset.univ.filter (fun i => origin i = w), classMass label i) =
      ((Finset.univ.filter (fun v => input v = w)).card : ℝ) := by
  let indicator : I → ℝ := fun i => if origin i = w then 1 else 0
  calc
    _ = indicator ⬝ᵥ classMass label := by
      simp [indicator, dotProduct, Finset.sum_filter, ite_mul]
    _ = lift label indicator ⬝ᵥ (fun _ => (1 : ℝ)) :=
      (lift_dot_parentMass label indicator (fun _ => (1 : ℝ))).symm
    _ = _ := by
      simp [indicator, dotProduct, horigin]

/-- The exact normalized class frequencies are the unique final solution
of the valid rank-`m-1` system on a nonempty population. -/
theorem class_solution_at_termination [Nonempty V]
    (label : V → I) (L : Submodule ℝ (I → ℝ))
    (hvalid : ∀ a ∈ L, a ⬝ᵥ classMass label = 0)
    (hrank : Module.finrank ℝ L + 1 = Fintype.card I)
    {y : I → ℝ} (hsolution : ∀ a ∈ L, a ⬝ᵥ y = 0)
    (hnormalized : ∑ i, y i = 1) :
    y = fun i => classMass label i / (Fintype.card V : ℝ) := by
  have hn : (∑ i, classMass label i) ≠ 0 := by
    rw [sum_classMass]
    exact_mod_cast Fintype.card_ne_zero (α := V)
  have hy := normalized_solution_unique L hn hvalid hrank hsolution hnormalized
  simpa only [sum_classMass] using hy

/-- The final aggregation in InputFrequency returns the actual fraction
of agents holding each original input. All program-state invariants used
at termination are explicit hypotheses. -/
theorem inputFrequency_correct_at_termination [Nonempty V] [DecidableEq Input]
    (label : V → I) (origin : I → Input) (input : V → Input)
    (horigin : ∀ v, origin (label v) = input v)
    (L : Submodule ℝ (I → ℝ))
    (hvalid : ∀ a ∈ L, a ⬝ᵥ classMass label = 0)
    (hrank : Module.finrank ℝ L + 1 = Fintype.card I)
    {y : I → ℝ} (hsolution : ∀ a ∈ L, a ⬝ᵥ y = 0)
    (hnormalized : ∑ i, y i = 1) (w : Input) :
    (∑ i ∈ Finset.univ.filter (fun i => origin i = w), y i) =
      ((Finset.univ.filter (fun v => input v = w)).card : ℝ) /
        (Fintype.card V : ℝ) := by
  rw [class_solution_at_termination label L hvalid hrank hsolution hnormalized]
  rw [← Finset.sum_div, classMass_by_origin label origin input horigin w]

end OneBit.Frequency
