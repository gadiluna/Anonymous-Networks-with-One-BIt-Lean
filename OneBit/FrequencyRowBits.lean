import OneBit.InputFrequencyExecution
import OneBit.RationalEliminationBits

/-!
# Concrete coefficient bounds throughout InputFrequency

Every row in the actual execution consists of signed observed neighbor counts
or copies of earlier coefficients. Consequently its canonical denominator is
one and its numerator magnitude is at most the population size. This closes
the input-height premise of the rational solver's size and cost analysis.
-/
namespace OneBit.FrequencyRowBits

open OneBit.FrequencyState OneBit.FrequencyLoop

variable {V : Type*} [Fintype V]

/-- Integer input rows, with a common bound on their absolute coefficients. -/
def IntegerRows (s : Config V) (n : ℕ) : Prop :=
  ∀ k j, (s.rows k j).den = 1 ∧ (s.rows k j).num.natAbs ≤ n

/-- A binary height sufficient for all integer coefficients of magnitude n. -/
def inputBits (n : ℕ) : ℕ := Nat.clog 2 (n + 1)

omit [Fintype V] in
theorem initial_integerRows (input : V → ℕ) (I : Finset ℕ)
    (hmem : ∀ v, input v ∈ I) (n : ℕ) :
    IntegerRows (initialConfig input I hmem) n := by
  intro k
  exact Fin.elim0 k

theorem signedRow_integer {m m' : ℕ} (parent : Fin m' → Fin m)
    (counts : Fin m' → ℕ) (S : Finset (Fin m)) (n : ℕ)
    (hc : ∀ j, counts j ≤ n) (j : Fin m') :
    (signedRow parent counts S j).den = 1 ∧
      (signedRow parent counts S j).num.natAbs ≤ n := by
  unfold signedRow
  split_ifs <;> simpa using hc j

omit [Fintype V] in
/-- Copying columns and appending the signed observation row preserves the
integer coefficient bound. -/
theorem refine_integerRows (s : Config V) (n : ℕ) (hs : IntegerRows s n)
    (m' : ℕ) (label : V → Fin m') (parent : Fin m' → Fin s.m)
    (counts : Fin m' → ℕ) (S : Finset (Fin s.m)) (hc : ∀ j, counts j ≤ n) :
    IntegerRows (FrequencyState.refine s m' label parent counts S) n := by
  intro k j
  refine Fin.lastCases ?_ (fun i => ?_) k
  · simpa only [FrequencyState.refine, materializeRows_eq, Fin.snoc_last] using
      signedRow_integer parent counts S n hc j
  · simpa only [FrequencyState.refine, materializeRows_eq, Fin.snoc_castSucc] using hs i (parent j)

theorem observed_count_le {m : ℕ} (old : V → Fin m) (obs : V → ℕ)
    (hsurj : Function.Surjective old) (n : ℕ) (hobs : ∀ v, obs v ≤ n)
    (j : Fin (CompactRefinement.fromObservations old obs hsurj).size) :
    (CompactRefinement.fromObservations old obs hsurj).count j ≤ n := by
  obtain ⟨v, rfl⟩ := CompactRefinement.refinedLabel_surjective old obs hsurj j
  rw [CompactRefinement.count_refinedLabel]
  exact hobs v

/-- The actual transition, using its actual graph observations, preserves
the population coefficient bound. -/
theorem advance_integerRows (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) {input : V → ℕ} (s : Checked input)
    (h : s.config.r + 1 < s.config.m)
    (hs : IntegerRows s.config (Fintype.card V)) :
    IntegerRows (InputFrequencyExecution.advance G hG U s h).config (Fintype.card V) := by
  let S := RationalElimination.chooseProgressSet s.config.rows
  let obs := CompactRefinement.oppositeCount (G s.clock) s.config.label (↑S)
  let C := CompactRefinement.fromObservations s.config.label obs s.valid.compact
  change IntegerRows (FrequencyState.refine s.config C.size
    (CompactRefinement.refinedLabel s.config.label obs s.valid.compact)
    C.parent C.count S) (Fintype.card V)
  apply refine_integerRows s.config (Fintype.card V) hs
  intro j
  apply observed_count_le s.config.label obs s.valid.compact
  intro v
  exact (CompactRefinement.oppositeCount_lt_card (G s.clock) s.config.label (↑S) v).le

/-- The bound holds at every finite loop prefix, including its terminal state. -/
theorem run_integerRows (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U fuel : ℕ) {input : V → ℕ} (s : Checked input)
    (hs : IntegerRows s.config (Fintype.card V)) :
    IntegerRows (run (InputFrequencyExecution.advance G hG U) fuel s).config
      (Fintype.card V) := by
  induction fuel generalizing s with
  | zero => exact hs
  | succ fuel ih =>
    simp only [run]
    split_ifs with h
    · exact ih _ (advance_integerRows G hG U s h hs)
    · exact hs

theorem execute_integerRows (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (input : V → ℕ) :
    IntegerRows (InputFrequencyExecution.execute G hG U input).config (Fintype.card V) := by
  apply run_integerRows
  exact initial_integerRows input _ _ _

omit [Fintype V] in
theorem input_height (s : Config V) (n : ℕ) (hs : IntegerRows s n)
    (k : Fin s.r) (j : Fin s.m) : EliminationSize.Height (s.rows k j) (inputBits n) := by
  constructor
  · exact (hs k j).2.trans ((Nat.le_succ n).trans (Nat.le_pow_clog (by decide) (n + 1)))
  · rw [(hs k j).1]
    exact Nat.one_le_pow _ _ (by decide)

theorem rational_independent (input : V → ℕ) (s : Config V) (hs : Valid input s) :
    LinearIndependent ℚ s.rows :=
  RationalElimination.rational_independent_of_real s.rows hs.independent

/-- The actual execution supplies all matrix assumptions needed by the
rational bit analysis; none is assumed about its final rows. -/
theorem execute_solver_assumptions (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (input : V → ℕ) :
    LinearIndependent ℚ (InputFrequencyExecution.execute G hG U input).config.rows ∧
    ∀ k j, EliminationSize.Height
      ((InputFrequencyExecution.execute G hG U input).config.rows k j)
      (inputBits (Fintype.card V)) := by
  exact ⟨rational_independent input _ (InputFrequencyExecution.execute G hG U input).valid,
    input_height _ _ (execute_integerRows G hG U input)⟩

/-- Every actual elimination entry, for any reachable valid configuration,
has the explicit polynomial binary-height bound. -/
theorem solver_entry_height (input : V → ℕ) (s : Config V) (hs : Valid input s)
    (hrows : IntegerRows s (Fintype.card V)) (j i : Fin s.m) :
    EliminationSize.Height ((RationalElimination.matrixState s.rows).col j i)
      (RationalElimination.storedBits s.m (inputBits (Fintype.card V))) := by
  exact RationalElimination.stored_entry_size s.rows (rational_independent input s hs) _
    (fun k l => (input_height s _ hrows k l).1)
    (fun k l => (input_height s _ hrows k l).2) j i

end OneBit.FrequencyRowBits
