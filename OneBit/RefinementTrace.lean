import OneBit.InputFrequencyExecution

/-!
# Fresh labels and tests in the executed InputFrequency loop

Each list entry is the number of fresh labels in one actual ConstraintRound.
An entry can be zero: a test that adds a constraint without splitting any
class still counts as a test. Unused fuel contributes no entries.
-/
namespace OneBit.RefinementTrace

open OneBit.FrequencyLoop OneBit.FrequencyState OneBit.InputFrequencyExecution

variable {V : Type*} [Fintype V] {input : V → ℕ}

/-- The same table as in `advance`, using the graph at the test's clock. -/
noncomputable def testTable (G : ℕ → SimpleGraph V) (s : Checked input) :
    CompactRefinement.Table s.config.m :=
  let S := RationalElimination.chooseProgressSet s.config.rows
  let obs := CompactRefinement.oppositeCount (G s.clock) s.config.label (↑S)
  CompactRefinement.fromObservations s.config.label obs s.valid.compact

/-- By the definition of Table.size, each nonminimum observed count in
an old class adds precisely one new label. -/
theorem advance_size (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (s : Checked input) (h : s.config.r + 1 < s.config.m) :
    (advance G hG U s h).config.m = s.config.m + (testTable G s).extras.card := rfl

/-- Read the fresh-label counts in execution order using the loop's own
guard and transition. No observations are taken after a failed guard. -/
noncomputable def freshByTest (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) : ℕ → Checked input → List ℕ
  | 0, _ => []
  | fuel + 1, s =>
    if h : s.config.r + 1 < s.config.m then
      (testTable G s).extras.card :: freshByTest G hG U fuel (advance G hG U s h)
    else []

/-- Along every prefix the new class count is the old count plus the sum
of fresh labels, while the row count increases by the number of tests. -/
theorem run_counts (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U fuel : ℕ) (s : Checked input) :
    (run (advance G hG U) fuel s).config.m =
        s.config.m + (freshByTest G hG U fuel s).sum ∧
      (run (advance G hG U) fuel s).config.r =
        s.config.r + (freshByTest G hG U fuel s).length := by
  induction fuel generalizing s with
  | zero => simp [run, freshByTest]
  | succ fuel ih =>
    simp only [run, freshByTest]
    split_ifs with h
    · obtain ⟨hm, hr⟩ := ih (advance G hG U s h)
      rw [advance_size] at hm
      rw [advance_rank] at hr
      rw [List.sum_cons, List.length_cons]
      omega
    · simp

noncomputable def executionTrace (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (input : V → ℕ) : List ℕ :=
  freshByTest G hG U U (initial input U)

/-- The initial partition is the distinct input set, and initially there
are no rows. Thus the final rank counts exactly the executed tests. -/
theorem execute_counts (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (input : V → ℕ) :
    (execute G hG U input).config.m =
        (inputSet input).card + (executionTrace G hG U input).sum ∧
      (execute G hG U input).config.r = (executionTrace G hG U input).length := by
  obtain ⟨hm, hr⟩ := run_counts G hG U U (initial input U)
  refine ⟨hm, ?_⟩
  exact hr.trans (Nat.zero_add _)

variable [Nonempty V]

/-- Lemma 5.3 for the concrete loop. For q input values and s fresh labels
the number of executed tests is exactly q + s - 1, hence at most n - 1. -/
theorem execute_bounds (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (hU : Fintype.card V ≤ U) (input : V → ℕ) :
    let trace := executionTrace G hG U input
    trace.sum ≤ Fintype.card V - (inputSet input).card ∧
      trace.length + 1 = (inputSet input).card + trace.sum ∧
      trace.length ≤ Fintype.card V - 1 := by
  dsimp only
  obtain ⟨hm, hr⟩ := execute_counts G hG U input
  have hclasses := classes_le_population input _ (execute G hG U input).valid
  have hdone := execute_done G hG U hU input
  omega

/-- Charge the clock only for initialization and the tests actually run. -/
theorem execute_clock_by_tests (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (hU : Fintype.card V ≤ U) (input : V → ℕ) :
    (execute G hG U input).clock ≤ (initial input U).clock +
      (executionTrace G hG U input).length *
        (11 * U * Fintype.card V * Nat.clog 2 (Fintype.card V + 2)) := by
  rw [← (execute_counts G hG U input).2]
  have hcost := run_cost (advance G hG U) (advance_rank G hG U) _
    (advance_cost G hG U hU) U (initial input U)
  exact hcost

end OneBit.RefinementTrace
