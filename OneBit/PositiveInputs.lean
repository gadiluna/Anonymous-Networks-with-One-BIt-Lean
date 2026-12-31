import OneBit.StateMachine

/-!
# The literal positive-integer input universe

Recoding the finite universe by `i ↦ i.val+1` preserves arbitrary machine
states, broadcasts and transitions. Only outputs are restricted back to the
finite universe for applying the lower bound; every correct raw output is
preserved, including when a machine emits out-of-universe sets at other times.
-/
namespace OneBit.PositiveInputs

open OneBit.ExecutionLowerBound

universe u v

/-- A deterministic one-bit broadcast-counting machine with natural-number
inputs and arbitrary finite-set outputs, including temporarily malformed ones. -/
structure NatCountingMachine where
  State : Type u
  init : ℕ → Bool → State
  send : ℕ → State → Bool
  next : ℕ → State → ℕ → ℕ → State
  output : ℕ → State → Finset ℕ

/-- Decode a finite-universe symbol as the corresponding positive integer. -/
def positiveValue {M : ℕ} (i : Fin (M + 1)) : ℕ := i.val + 1

/-- Restrict a raw output to the known finite universe and recode its values. -/
def restrictOutput (M : ℕ) (raw : Finset ℕ) : Finset (Fin (M + 1)) :=
  Finset.univ.filter (fun i => positiveValue i ∈ raw)

/-- The adapted machine has exactly the same states, broadcasts and two-count
transition function as the original machine. -/
def toCountingMachine (M : ℕ) (A : NatCountingMachine.{u}) : StateMachine.CountingMachine.{u} M where
  State := A.State
  init i leader := A.init (positiveValue i) leader
  send := A.send
  next := A.next
  output t state := restrictOutput M (A.output t state)

/-- Actual positive input assignment for the selected network. -/
def positiveInput {M m : ℕ} (S : Selection M m) (v : Population S) : ℕ :=
  positiveValue (vertexInput S v)

theorem positiveValue_bounds {M : ℕ} (i : Fin (M + 1)) :
    1 ≤ positiveValue i ∧ positiveValue i ≤ M + 1 := by
  unfold positiveValue
  have := i.isLt
  omega

theorem positiveValue_injective (M : ℕ) :
    Function.Injective (@positiveValue M) := by
  intro i j h
  apply Fin.ext
  unfold positiveValue at h
  omega

/-- Every actual value is literally in {1,...,M+1}. -/
theorem positiveInput_bounds {M m : ℕ} (S : Selection M m) (v : Population S) :
    1 ≤ positiveInput S v ∧ positiveInput S v ≤ M + 1 :=
  positiveValue_bounds (vertexInput S v)

/-- Recoding preserves the manuscript's distinct-input strengthening. -/
theorem positiveInput_injective {M m : ℕ} (S : Selection M m) :
    Function.Injective (positiveInput S) :=
  (positiveValue_injective M).comp (vertexInput_injective S)

/-- Restricting a correct positive-integer input set yields exactly its
finite-universe representation. -/
theorem restrictOutput_actual_inputs {M : ℕ} {V : Type v} [Fintype V]
    (input : V → Fin (M + 1)) :
    restrictOutput M (Finset.univ.image (fun v => positiveValue (input v))) =
      Finset.univ.image input := by
  classical
  ext i
  simp only [restrictOutput, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_image]
  constructor
  · rintro ⟨v, hi⟩
    exact ⟨v, positiveValue_injective M hi⟩
  · rintro ⟨v, hi⟩
    exact ⟨v, congrArg positiveValue hi⟩

/-- The exact set on which output correctness is judged after recoding. -/
theorem restrictOutput_correctOutput {M m : ℕ} (S : Selection M m) :
    restrictOutput M (Finset.univ.image (positiveInput S)) = correctOutput S := by
  rw [correctOutput_eq_actual_inputs]
  exact restrictOutput_actual_inputs (vertexInput S)

/-- Every correct raw output remains correct after restricting it; no premise
excludes out-of-universe outputs at other times. -/
theorem raw_correct_implies_adapted_correct {M m : ℕ} (A : NatCountingMachine.{u})
    (S : Selection M m) (t : ℕ) (state : A.State)
    (hcorrect : A.output t state = Finset.univ.image (positiveInput S)) :
    (toCountingMachine M A).output t state = correctOutput S := by
  change restrictOutput M (A.output t state) = correctOutput S
  rw [hcorrect, restrictOutput_correctOutput]

/-- A lower-bound error after restriction forces an error in the original
natural-number output. -/
theorem adapted_wrong_implies_raw_wrong {M m : ℕ} (A : NatCountingMachine.{u})
    (S : Selection M m) (t : ℕ) (state : A.State)
    (hwrong : (toCountingMachine M A).output t state ≠ correctOutput S) :
    A.output t state ≠ Finset.univ.image (positiveInput S) := by
  intro hcorrect
  exact hwrong (raw_correct_implies_adapted_correct A S t state hcorrect)

/-- The initial state is exactly that of the original positive-integer input. -/
@[simp] theorem adapted_init {M m : ℕ} (A : NatCountingMachine.{u})
    (S : Selection M m) (v : Population S) :
    (toCountingMachine M A).init (vertexInput S v) (leaderFlag v) =
      A.init (positiveInput S v) (leaderFlag v) := rfl

/-- Broadcasts and transitions are unchanged, with both received counts intact. -/
@[simp] theorem adapted_transition (M : ℕ) (A : NatCountingMachine.{u})
    (t : ℕ) (state : A.State) (zeroCount oneCount : ℕ) :
    (toCountingMachine M A).next t state zeroCount oneCount =
      A.next t state zeroCount oneCount := rfl

end OneBit.PositiveInputs
