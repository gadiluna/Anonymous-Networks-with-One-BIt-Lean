import OneBit.InputSetLowerBound

/-!
# Stabilization lower bounds by projecting outputs to their support

On the sparse-ring adversary of Theorem 3.1, the graph in each round is
chosen from the outgoing bits. Replacing the output function therefore
leaves the entire execution unchanged. We prove this for arbitrary output
types, then compute the support of a multiset and of a frequency map.
-/

namespace OneBit.SupportLower

open OneBit.ExecutionLowerBound OneBit.InputSetLowerBound OneBit.PositiveInputs

universe u

/-- The deterministic one-bit interface with a general output type. State
and output functions can depend on the fixed common parameters n and N. -/
structure Machine (Output : Type) where
  State : Type u
  init : ℕ → Bool → State
  send : ℕ → State → Bool
  next : ℕ → State → ℕ → ℕ → State
  output : ℕ → State → Output

variable {Output : Type} {M m : ℕ}

/-- The support is computed locally from the returned object. Initialization,
broadcasts and transitions are copied verbatim. -/
def project (A : Machine.{u} Output) (support : Output → Finset ℕ) :
    NatCountingMachine.{u} where
  State := A.State
  init := A.init
  send := A.send
  next := A.next
  output t s := support (A.output t s)

/-- Actual run of the original machine on the same adaptive ring strategy
as in the input-set proof. All agents send before updating their states. -/
noncomputable def run (A : Machine.{u} Output) (hm : 2 ≤ m) (S : Selection M m) :
    ℕ → Population S → A.State
  | 0, v => A.init (positiveInput S v) (leaderFlag v)
  | t + 1, v =>
    let old := run A hm S t
    let b := fun w => A.send t (old w)
    let G := Adversary.chosenGraph (population_at_least_three hm S) b
    A.next t (old v) (StateMachine.zeroObservation G b v) (Adversary.observation G b v)

/-- Each graph used above is a connected simple cycle with at most four
active vertices, for the actual outgoing vector of the original machine. -/
theorem run_graph_sparse (A : Machine.{u} Output) (hm : 2 ≤ m) (S : Selection M m) (t : ℕ) :
    let b := fun v => A.send t (run A hm S t v)
    Adversary.IsSparseRing b (Adversary.chosenGraph (population_at_least_three hm S) b) :=
  Adversary.chosenGraph_spec _ _

/-- The adapter used in the input-set theorem reaches exactly the same
state at every time as direct execution with the two physical counts. -/
theorem projected_run_eq (A : Machine.{u} Output) (support : Output → Finset ℕ)
    (hm : 2 ≤ m) (S : Selection M m) (t : ℕ) :
    positiveExecStates (project A support) hm S t = run A hm S t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold positiveExecStates StateMachine.execStates at ih ⊢
    funext v
    rw [StateMachine.runStates, ih, StateMachine.onRings_actual_transition, run]
    rfl

/-- Apply Theorem 3.1 to a local projection. The resulting condition on
stabilization refers to the states of the original machine. -/
theorem projected_stabilization_lower_bound (n N : ℕ) (hn : 1024 ≤ n) (hN : 2 * n ≤ N)
    (A : Machine.{u} Output) (support : Output → Finset ℕ) :
    ∃ S : Selection (N - 1) (n - 1), ∀ τ : ℕ,
      (∀ t, τ ≤ t → ∀ v : Population S,
        support (A.output t (run A (by omega : 2 ≤ n - 1) S t v)) =
          Finset.univ.image (positiveInput S)) →
      (n : ℝ) ^ 2 * Real.log ((N : ℝ) / n) / (128 * Real.log n) < (τ : ℝ) := by
  obtain ⟨S, hS⟩ := positive_input_stabilization_lower_bound n N hn hN (project A support)
  refine ⟨S, fun τ hstable => hS τ ?_⟩
  intro t ht v
  rw [projected_run_eq]
  exact hstable t ht v

/-- The correct multiset contains one occurrence per agent, including
repetitions. Forgetting multiplicities yields the exact input set. -/
theorem multiset_support_eq {V : Type*} [Fintype V] (x : V → ℕ) :
    (Finset.univ.val.map x).toFinset = Finset.univ.image x := by
  ext a
  simp

/-- Input Multiset inherits Theorem 3.1 on one fixed execution. The only
correctness premise concerns the actual multiset output, with no supplied
support and no extra communication rounds. -/
theorem input_multiset_stabilization_lower_bound (n N : ℕ) (hn : 1024 ≤ n)
    (hN : 2 * n ≤ N) (A : Machine.{u} (Multiset ℕ)) :
    ∃ S : Selection (N - 1) (n - 1), ∀ τ : ℕ,
      (∀ t, τ ≤ t → ∀ v : Population S,
        A.output t (run A (by omega : 2 ≤ n - 1) S t v) =
          Finset.univ.val.map (positiveInput S)) →
      (n : ℝ) ^ 2 * Real.log ((N : ℝ) / n) / (128 * Real.log n) < (τ : ℝ) := by
  obtain ⟨S, hS⟩ := projected_stabilization_lower_bound n N hn hN A Multiset.toFinset
  refine ⟨S, fun τ hstable => hS τ ?_⟩
  intro t ht v
  rw [hstable t ht v, multiset_support_eq]

/-- Extract the support by checking each value of the known input universe.
This is defined even on arbitrary intermediate outputs. -/
def frequencySupport (N : ℕ) (f : ℕ → ℚ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun a => f a ≠ 0)

/-- A correct relative multiplicity is nonzero exactly for values that
occur. The output outside the promised input universe is immaterial. -/
theorem frequency_support_eq {V : Type*} [Fintype V] (N : ℕ) (x : V → ℕ)
    (hx : ∀ v, 1 ≤ x v ∧ x v ≤ N) (f : ℕ → ℚ)
    (hf : ∀ a, 1 ≤ a ∧ a ≤ N →
      f a = ((Finset.univ.filter (fun w => x w = a)).card : ℚ) / Fintype.card V) :
    frequencySupport N f = Finset.univ.image x := by
  ext a
  simp only [frequencySupport, Finset.mem_filter, Finset.mem_Icc,
    Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨ha, hne⟩
    by_contra! h
    rw [hf a ha] at hne
    simp [h] at hne
  · rintro ⟨v, rfl⟩
    refine ⟨hx v, ?_⟩
    rw [hf _ (hx v)]
    have hc : 0 < (Finset.univ.filter (fun w => x w = x v)).card :=
      Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩
    have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    positivity

/-- Input Frequency inherits the same stabilization lower bound. Only
relative multiplicities on 1,...,N are required to stabilize. -/
theorem input_frequency_stabilization_lower_bound (n N : ℕ) (hn : 1024 ≤ n)
    (hN : 2 * n ≤ N) (A : Machine.{u} (ℕ → ℚ)) :
    ∃ S : Selection (N - 1) (n - 1), ∀ τ : ℕ,
      (∀ t, τ ≤ t → ∀ v : Population S, ∀ a, 1 ≤ a ∧ a ≤ N →
        A.output t (run A (by omega : 2 ≤ n - 1) S t v) a =
          ((Finset.univ.filter (fun w => positiveInput S w = a)).card : ℚ) / n) →
      (n : ℝ) ^ 2 * Real.log ((N : ℝ) / n) / (128 * Real.log n) < (τ : ℝ) := by
  obtain ⟨S, hS⟩ := projected_stabilization_lower_bound n N hn hN A (frequencySupport N)
  refine ⟨S, fun τ hstable => hS τ ?_⟩
  intro t ht v
  refine frequency_support_eq N (positiveInput S) ?_ _ ?_
  · intro w
    have hw := positiveInput_bounds S w
    exact ⟨hw.1, by omega⟩
  · intro a ha
    have hcard : Fintype.card (Population S) = n := by rw [population_card]; omega
    rw [hcard]
    exact hstable t ht v a ha

end OneBit.SupportLower
