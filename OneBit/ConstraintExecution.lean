import OneBit.CompactRefinement
import OneBit.DistinctExecution

/-!
# Sequential physical execution of ConstraintRound

The test is one original-model broadcast/count round. Each subsequent class
call starts when the previous literal DistinctValues execution returns.
All compact labels and shared arrays are built from the sets returned to
each individual agent. Canonical global observations occur only in the
correctness specification.
-/
namespace OneBit.ConstraintExecution

open OneBit.CompactRefinement

variable {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}

structure CallsState (V : Type*) (m : ℕ) where
  clock : ℕ
  returned : Fin m → V → Finset ℕ

/-- Sequentially invoke classes 0,...,k−1. Clock advancement uses the actual
returned duration, not a precomputed bound or a global input maximum. -/
noncomputable def runCalls (G : ℕ → SimpleGraph V) (U start : ℕ)
    (old : V → Fin m) (obs : V → ℕ) : ℕ → CallsState V m
  | 0 => ⟨start + 1, fun _ _ => ∅⟩
  | k + 1 =>
    let s := runCalls G U start old obs k
    if hk : k < m then
      let x : Fin m := ⟨k, hk⟩
      let answer := DistinctExecution.call G U s.clock (callInput old obs x)
      ⟨s.clock + answer.rounds, Function.update s.returned x answer.output⟩
    else s

theorem runCalls_spec (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (hU : Fintype.card V ≤ U) (start : ℕ)
    (old : V → Fin m) (obs : V → ℕ) (k : ℕ) (hk : k ≤ m) :
    (runCalls G U start old obs k).clock = callStart start U old obs k ∧
      ∀ (x : Fin m), x.val < k → ∀ v,
        (runCalls G U start old obs k).returned x v = callValues old obs x := by
  induction k with
  | zero =>
    constructor
    · simp [runCalls]
    · intro x hx; omega
  | succ k ih =>
    have hkm : k < m := by omega
    obtain ⟨htime, hout⟩ := ih (by omega)
    let xk : Fin m := ⟨k, hkm⟩
    let prev := runCalls G U start old obs k
    let answer := DistinctExecution.call G U prev.clock (callInput old obs xk)
    have hr := DistinctExecution.call_rounds G hG U hU prev.clock (callInput old obs xk)
    constructor
    · change CallsState.clock (if h : k < m then _ else _) = _
      rw [dif_pos hkm]
      change prev.clock + answer.rounds = _
      rw [show answer.rounds = (U - 1) *
          (DistinctValues.distinctWithCost (callValues old obs xk)).2 from hr]
      rw [show prev.clock = callStart start U old obs k from htime]
      exact (callStart_successor start U old obs xk).symm
    · intro x hx v
      change CallsState.returned (if h : k < m then _ else _) x v = _
      rw [dif_pos hkm]
      change Function.update prev.returned xk answer.output x v = _
      by_cases he : x = xk
      · subst x
        simp only [Function.update_self]
        exact DistinctExecution.call_outputs G hG U hU prev.clock (callInput old obs xk) v
      · rw [Function.update_of_ne he]
        apply hout x
        have hne : x.val ≠ k := fun h => he (Fin.ext h)
        omega

theorem runCalls_clock (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (hU : Fintype.card V ≤ U) (start : ℕ)
    (old : V → Fin m) (obs : V → ℕ) :
    (runCalls G U start old obs m).clock = start + duration U old obs := by
  rw [(runCalls_spec G hG U hU start old obs m le_rfl).1, callStart_end]

theorem runCalls_outputs (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (hU : Fintype.card V ≤ U) (start : ℕ)
    (old : V → Fin m) (obs : V → ℕ) (v : V) (x : Fin m) :
    (runCalls G U start old obs m).returned x v = callValues old obs x :=
  (runCalls_spec G hG U hU start old obs m le_rfl).2 x x.isLt v

/-- The count table actually built by an agent after its final class call. -/
noncomputable def executedTable (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (hU : Fintype.card V ≤ U) (start : ℕ)
    (old : V → Fin m) (obs : V → ℕ) (hsurj : Function.Surjective old) (v : V) : Table m :=
  localTable old obs hsurj (fun x => (runCalls G U start old obs m).returned x v)
    (runCalls_outputs G hG U hU start old obs v)

theorem executedTable_eq (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (hU : Fintype.card V ≤ U) (start : ℕ)
    (old : V → Fin m) (obs : V → ℕ) (hsurj : Function.Surjective old) (v : V) :
    executedTable G hG U hU start old obs hsurj v = fromObservations old obs hsurj :=
  localTable_eq _ _ _ _ _

noncomputable def executedLabel (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (hU : Fintype.card V ≤ U) (start : ℕ)
    (old : V → Fin m) (obs : V → ℕ) (hsurj : Function.Surjective old) (v : V) :
    Fin (executedTable G hG U hU start old obs hsurj v).size :=
  localLabel old obs hsurj (fun x => (runCalls G U start old obs m).returned x v)
    (runCalls_outputs G hG U hU start old obs v) v

theorem executedLabel_value (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (hU : Fintype.card V ≤ U) (start : ℕ)
    (old : V → Fin m) (obs : V → ℕ) (hsurj : Function.Surjective old) (v : V) :
    (executedLabel G hG U hU start old obs hsurj v).val =
      (refinedLabel old obs hsurj v).val := localLabel_value _ _ _ _ _ _

/-- A single dependent packet contains all common returned arrays, including
the ordered list of lifted and appended constraints. -/
def packet {r : ℕ} (C : Table m) (rows : Fin r → Fin m → ℚ) (S : Finset (Fin m)) :
    Σ d : ℕ, (Fin d → Fin m) × (Fin d → ℕ) × (Fin (r + 1) → Fin d → ℚ) :=
  ⟨C.size, C.parent, C.count, C.orderedRows rows S⟩

theorem executedPacket_eq {r : ℕ} (G : ℕ → SimpleGraph V)
    (hG : ∀ t, (G t).Connected) (U : ℕ) (hU : Fintype.card V ≤ U) (start : ℕ)
    (old : V → Fin m) (obs : V → ℕ) (hsurj : Function.Surjective old)
    (rows : Fin r → Fin m → ℚ) (S : Finset (Fin m)) (v : V) :
    packet (executedTable G hG U hU start old obs hsurj v) rows S =
      packet (fromObservations old obs hsurj) rows S := by
  rw [executedTable_eq]

/-- The physical test round and all physically executed class calls have
the claimed total duration; every label/data premise is derived. -/
theorem constraint_execution_bound (G : ℕ → SimpleGraph V)
    (hG : ∀ t, (G t).Connected) (U : ℕ) (hU : Fintype.card V ≤ U) (start : ℕ)
    (old : V → Fin m) (hsurj : Function.Surjective old) (S : Finset (Fin m)) :
    let obs := oppositeCount (G start) old (↑S)
    (runCalls G U start old obs m).clock ≤ start +
      11 * U * (fromObservations old obs hsurj).size *
        Nat.clog 2 (Fintype.card V + 2) := by
  letI : Nonempty V := (hG start).nonempty
  dsimp only
  rw [runCalls_clock G hG U hU]
  exact Nat.add_le_add_left (test_duration_bound (G start) old (↑S) hsurj U hU) _

end OneBit.ConstraintExecution
