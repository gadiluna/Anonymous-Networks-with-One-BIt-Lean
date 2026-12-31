import OneBit.LowerBoundMain
import OneBit.ExecutionLowerBound
import OneBit.PositiveInputs

/-!
# Explicit input-set stabilization lower bound

For n≥1024 and N≥2n, every anonymous deterministic algorithm has a constructed
admissible execution whose output is wrong at floor(n² log(N/n)/(128 log n)).
The execution has n agents, distinct inputs in an N-element universe, exactly
one leader, and an actual connected ring in each round. The algorithm interface
allows arbitrary dependence on its input, flag, time, and complete local history.
-/

namespace OneBit.InputSetLowerBound

open OneBit.ExecutionLowerBound OneBit.LowerBoundScale

universe u

/-- Main finite theorem at the explicit asymptotic time scale. -/
theorem input_set_lower_bound (n N : ℕ) (hn : 1024 ≤ n) (hN : 2 * n ≤ N)
    (A : Algorithm (N - 1)) :
    ∃ (S : Selection (N - 1) (n - 1)) (v : ↥S.val),
      A.output (horizon n N) v.val.castSucc false
        (execHistory A (by omega : 2 ≤ n - 1) S (horizon n N) (some v)) ≠
          correctOutput S := by
  have hp := LowerBoundMain.quiet_history_parameters n N hn hN
  exact finite_adversarial_lower_bound A (by omega) hp.1 hp.2

/-- There is a single admissible execution for which every stabilization time
exceeds the explicit scale. In particular this proves the claimed worst-case
Omega bound with universal constant 1/128 and threshold 1024. -/
theorem stabilization_lower_bound (n N : ℕ) (hn : 1024 ≤ n) (hN : 2 * n ≤ N)
    (A : Algorithm (N - 1)) :
    ∃ S : Selection (N - 1) (n - 1), ∀ τ : ℕ,
      (∀ t, τ ≤ t → ∀ v : Population S,
        A.output t (vertexInput S v) (leaderFlag v)
          (execHistory A (by omega : 2 ≤ n - 1) S t v) = correctOutput S) →
      (n : ℝ) ^ 2 * Real.log ((N : ℝ) / n) / (128 * Real.log n) < (τ : ℝ) := by
  obtain ⟨S, v, hbad⟩ := input_set_lower_bound n N hn hN A
  refine ⟨S, ?_⟩
  intro τ hstable
  have hlt : horizon n N < τ := by
    by_contra hnot
    have hcorrect := hstable (horizon n N) (by omega) (some v)
    exact hbad hcorrect
  exact Nat.lt_of_floor_lt hlt

/-- Any common stabilization bound, even just for the explicitly constructed
ring executions, must exceed the claimed scale. -/
theorem uniform_stabilization_bound (n N : ℕ) (hn : 1024 ≤ n) (hN : 2 * n ≤ N)
    (A : Algorithm (N - 1)) (τ : ℕ)
    (hstable : ∀ (S : Selection (N - 1) (n - 1)) t, τ ≤ t → ∀ v : Population S,
      A.output t (vertexInput S v) (leaderFlag v)
        (execHistory A (by omega : 2 ≤ n - 1) S t v) = correctOutput S) :
    (n : ℝ) ^ 2 * Real.log ((N : ℝ) / n) / (128 * Real.log n) < (τ : ℝ) := by
  obtain ⟨S, hS⟩ := stabilization_lower_bound n N hn hN A
  exact hS τ (hstable S)

/-- The witness has all the structural properties in the manuscript's theorem.
In particular, the universe has N values, not N+1, and every communication
graph is isomorphic to a simple cycle on exactly n vertices. -/
theorem input_set_lower_bound_with_admissibility (n N : ℕ)
    (hn : 1024 ≤ n) (hN : 2 * n ≤ N) (A : Algorithm (N - 1)) :
    Fintype.card (Fin ((N - 1) + 1)) = N ∧
    ∃ S : Selection (N - 1) (n - 1),
      Fintype.card (Population S) = n ∧
      Function.Injective (vertexInput S) ∧
      (∃! v : Population S, leaderFlag v = true) ∧
      (∀ t, (execGraph A (by omega : 2 ≤ n - 1) S t).Connected ∧
        Nonempty (execGraph A (by omega : 2 ≤ n - 1) S t ≃g
          SimpleGraph.cycleGraph (Fintype.card (Population S)))) ∧
      ∃ v : ↥S.val,
        A.output (horizon n N) v.val.castSucc false
          (execHistory A (by omega : 2 ≤ n - 1) S (horizon n N) (some v)) ≠
            Finset.univ.image (vertexInput S) := by
  refine ⟨by simp; omega, ?_⟩
  obtain ⟨S, v, hbad⟩ := input_set_lower_bound n N hn hN A
  refine ⟨S, ?_, vertexInput_injective S, unique_leader S, ?_, v, ?_⟩
  · rw [population_card]; omega
  · intro t
    have hgraph := execGraph_sparse A (by omega : 2 ≤ n - 1) S t
    exact ⟨hgraph.2.1, hgraph.1⟩
  · simpa only [← correctOutput_eq_actual_inputs S] using hbad

/-- The same failure for an arbitrary-memory state machine receiving both
physical zero- and one-message counts. -/
theorem counting_machine_lower_bound (n N : ℕ) (hn : 1024 ≤ n) (hN : 2 * n ≤ N)
    (A : StateMachine.CountingMachine.{u} (N - 1)) :
    ∃ (S : Selection (N - 1) (n - 1)) (v : ↥S.val),
      A.output (horizon n N)
        (StateMachine.execStates (StateMachine.onRings A)
          (by omega : 2 ≤ n - 1) S (horizon n N) (some v)) ≠ correctOutput S := by
  obtain ⟨S, v, hbad⟩ := input_set_lower_bound n N hn hN
    (StateMachine.toAlgorithm (StateMachine.onRings A))
  refine ⟨S, v, ?_⟩
  change (StateMachine.toAlgorithm (StateMachine.onRings A)).output (horizon n N)
    (vertexInput S (some v)) (leaderFlag (some v)) _ ≠ correctOutput S at hbad
  rw [StateMachine.execOutputs_match] at hbad
  exact hbad

/-- Every stabilization time of a worst-case execution of an arbitrary
state machine exceeds the explicit scale. -/
theorem counting_machine_stabilization_lower_bound (n N : ℕ)
    (hn : 1024 ≤ n) (hN : 2 * n ≤ N)
    (A : StateMachine.CountingMachine.{u} (N - 1)) :
    ∃ S : Selection (N - 1) (n - 1), ∀ τ : ℕ,
      (∀ t, τ ≤ t → ∀ v : Population S,
        A.output t (StateMachine.execStates (StateMachine.onRings A)
          (by omega : 2 ≤ n - 1) S t v) = correctOutput S) →
      (n : ℝ) ^ 2 * Real.log ((N : ℝ) / n) / (128 * Real.log n) < (τ : ℝ) := by
  obtain ⟨S, hS⟩ := stabilization_lower_bound n N hn hN
    (StateMachine.toAlgorithm (StateMachine.onRings A))
  refine ⟨S, fun τ hstable => hS τ ?_⟩
  intro t ht v
  rw [StateMachine.execOutputs_match]
  exact hstable t ht v

/-- States of the original natural-input, two-count machine on the concrete
adversarial execution. Recoding changes no state, broadcast or transition. -/
noncomputable def positiveExecStates {M m : ℕ} (A : PositiveInputs.NatCountingMachine.{u})
    (hm : 2 ≤ m) (S : Selection M m) : ℕ → Population S → A.State :=
  StateMachine.execStates (StateMachine.onRings (PositiveInputs.toCountingMachine M A)) hm S

/-- Literal positive-integer version: n distinct inputs from {1,...,N}, one
leader, a connected ring in every round, and a wrong actual output at T. -/
theorem positive_input_lower_bound (n N : ℕ) (hn : 1024 ≤ n) (hN : 2 * n ≤ N)
    (A : PositiveInputs.NatCountingMachine.{u}) :
    ∃ S : Selection (N - 1) (n - 1),
      Fintype.card (Population S) = n ∧
      Function.Injective (PositiveInputs.positiveInput S) ∧
      (∀ v : Population S, 1 ≤ PositiveInputs.positiveInput S v ∧
        PositiveInputs.positiveInput S v ≤ N) ∧
      (∃! v : Population S, leaderFlag v = true) ∧
      (∀ t, (execGraph (StateMachine.toAlgorithm
        (StateMachine.onRings (PositiveInputs.toCountingMachine (N - 1) A)))
        (by omega : 2 ≤ n - 1) S t).Connected ∧
        Nonempty (execGraph (StateMachine.toAlgorithm
          (StateMachine.onRings (PositiveInputs.toCountingMachine (N - 1) A)))
          (by omega : 2 ≤ n - 1) S t ≃g
          SimpleGraph.cycleGraph (Fintype.card (Population S)))) ∧
      ∃ v : ↥S.val, A.output (horizon n N)
        (positiveExecStates A (by omega : 2 ≤ n - 1) S (horizon n N) (some v)) ≠
          Finset.univ.image (PositiveInputs.positiveInput S) := by
  obtain ⟨S, v, hbad⟩ := counting_machine_lower_bound n N hn hN
    (PositiveInputs.toCountingMachine (N - 1) A)
  refine ⟨S, ?_, PositiveInputs.positiveInput_injective S, ?_, unique_leader S, ?_, v, ?_⟩
  · rw [population_card]; omega
  · intro w
    have h := PositiveInputs.positiveInput_bounds S w
    exact ⟨h.1, by omega⟩
  · intro t
    have hgraph := execGraph_sparse (StateMachine.toAlgorithm
      (StateMachine.onRings (PositiveInputs.toCountingMachine (N - 1) A)))
      (by omega : 2 ≤ n - 1) S t
    exact ⟨hgraph.2.1, hgraph.1⟩
  · exact PositiveInputs.adapted_wrong_implies_raw_wrong A S (horizon n N) _ hbad

/-- The manuscript's stabilization lower bound with literal positive natural
inputs and arbitrary finite-set outputs. This allows even out-of-universe
outputs before stabilization. -/
theorem positive_input_stabilization_lower_bound (n N : ℕ)
    (hn : 1024 ≤ n) (hN : 2 * n ≤ N) (A : PositiveInputs.NatCountingMachine.{u}) :
    ∃ S : Selection (N - 1) (n - 1), ∀ τ : ℕ,
      (∀ t, τ ≤ t → ∀ v : Population S,
        A.output t (positiveExecStates A (by omega : 2 ≤ n - 1) S t v) =
          Finset.univ.image (PositiveInputs.positiveInput S)) →
      (n : ℝ) ^ 2 * Real.log ((N : ℝ) / n) / (128 * Real.log n) < (τ : ℝ) := by
  obtain ⟨S, hS⟩ := counting_machine_stabilization_lower_bound n N hn hN
    (PositiveInputs.toCountingMachine (N - 1) A)
  refine ⟨S, fun τ hstable => hS τ ?_⟩
  intro t ht v
  exact PositiveInputs.raw_correct_implies_adapted_correct A S t _ (hstable t ht v)

end OneBit.InputSetLowerBound
