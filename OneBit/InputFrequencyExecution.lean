import OneBit.FrequencyLoop
import OneBit.CompactRefinement
import OneBit.RationalElimination
import OneBit.DistinctValues
import OneBit.UpperBounds

/-!
# InputFrequency: initialization, invariant induction, termination and output

The transition uses the actual graph at its clock, deterministic rational
progress selection, the canonical compact refinement, and the exact sum of
DistinctValues call durations. ConstraintExecution separately establishes
that these transitions are realized by the local communication programs.
-/
namespace OneBit.InputFrequencyExecution

open scoped BigOperators
open OneBit.FrequencyState OneBit.FrequencyLoop

variable {V : Type*} [Fintype V] [Nonempty V]

noncomputable def advance (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) {input : V → ℕ} (s : Checked input)
    (h : s.config.r + 1 < s.config.m) : Checked input := by
  let S := RationalElimination.chooseProgressSet s.config.rows
  let obs := CompactRefinement.oppositeCount (G s.clock) s.config.label (↑S)
  let C := CompactRefinement.fromObservations s.config.label obs s.valid.compact
  let label := CompactRefinement.refinedLabel s.config.label obs s.valid.compact
  refine ⟨FrequencyState.refine s.config C.size label C.parent C.count S, ?_,
    s.clock + CompactRefinement.duration U s.config.label obs⟩
  apply refine_valid input s.config s.valid C.size label
    (CompactRefinement.refinedLabel_surjective _ _ _) C.parent
    (CompactRefinement.parent_refinedLabel _ _ _) C.count S
  · exact RationalElimination.progress_correct s.config.rows (by omega) (masses s.config)
      (masses_positive input s.config s.valid) s.valid.constraints
  · exact hG s.clock
  · intro v
    rw [CompactRefinement.count_refinedLabel]
    exact CompactRefinement.oppositeCount_eq_degree _ _ _ _

omit [Nonempty V] in
@[simp] theorem advance_rank (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) {input : V → ℕ} (s : Checked input) (h : s.config.r + 1 < s.config.m) :
    (advance G hG U s h).config.r = s.config.r + 1 := rfl

theorem advance_cost (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (hU : Fintype.card V ≤ U) {input : V → ℕ}
    (s : Checked input) (h : s.config.r + 1 < s.config.m) :
    (advance G hG U s h).clock ≤ s.clock +
      11 * U * Fintype.card V * Nat.clog 2 (Fintype.card V + 2) := by
  let S := RationalElimination.chooseProgressSet s.config.rows
  let obs := CompactRefinement.oppositeCount (G s.clock) s.config.label (↑S)
  have hb := CompactRefinement.duration_bound s.config.label obs s.valid.compact U
    (Fintype.card V + 1)
    (CompactRefinement.test_callInput_bound (G s.clock) s.config.label (↑S))
  have hc := CompactRefinement.refined_size_le_population s.config.label obs s.valid.compact
  have hm := Nat.mul_le_mul_right (Nat.clog 2 (Fintype.card V + 2))
    (Nat.mul_le_mul_left (10 * U) hc)
  have hn : 0 < Fintype.card V := Fintype.card_pos
  have hu : 0 < U := lt_of_lt_of_le hn hU
  have hl : 0 < Nat.clog 2 (Fintype.card V + 2) := Nat.clog_pos (by omega) (by omega)
  have hp : 0 < U * Fintype.card V * Nat.clog 2 (Fintype.card V + 2) := by positivity
  change s.clock + CompactRefinement.duration U s.config.label obs ≤ _
  simp only [Nat.add_assoc] at hb
  nlinarith

def inputSet (input : V → ℕ) : Finset ℕ := Finset.univ.image input

omit [Nonempty V] in
theorem mem_inputSet (input : V → ℕ) (v : V) : input v ∈ inputSet input :=
  Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩

/-- The common data formed from the returned distinct input set, with the
exact communication clock of that initial invocation. -/
def initial (input : V → ℕ) (U : ℕ) : Checked input where
  config := initialConfig input (inputSet input) (mem_inputSet input)
  valid := initialConfig_valid input (inputSet input) (mem_inputSet input) (by
    intro x hx
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hx
    exact ⟨v, hv⟩)
  clock := (U - 1) * (DistinctValues.distinctWithCost (inputSet input)).2

noncomputable def execute (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (input : V → ℕ) : Checked input :=
  FrequencyLoop.run (advance G hG U) U (initial input U)

theorem execute_done (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (hU : Fintype.card V ≤ U) (input : V → ℕ) :
    (execute G hG U input).config.r + 1 = (execute G hG U input).config.m := by
  exact run_known_bound_done (advance G hG U) (advance_rank G hG U) U hU (initial input U)

/-- Exact rational local postprocessing of the computed normalized solution. -/
def output (s : Config V) : ℕ → ℚ :=
  let q := RationalElimination.normalizedSolution s.rows
  fun w => ∑ j ∈ Finset.univ.filter (fun j => s.origin j = w), q j

def support (s : Config V) : Finset ℕ := Finset.univ.image s.origin

omit [Nonempty V] in
theorem support_eq_inputs (input : V → ℕ) (s : Config V) (hs : Valid input s) :
    support s = inputSet input := by
  ext w
  simp only [support, inputSet, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨v, hv⟩ := hs.compact i
    exact ⟨v, (hs.origins v).symm.trans (by simpa only [hv] using hi)⟩
  · rintro ⟨v, hv⟩
    exact ⟨s.label v, (hs.origins v).trans hv⟩

omit [Nonempty V] in
theorem output_at_done (input : V → ℕ) (s : Config V) (hs : Valid input s)
    (hdone : s.r + 1 = s.m) (w : ℕ) :
    output s w = ((Finset.univ.filter (fun v => input v = w)).card : ℚ) /
      (Fintype.card V : ℚ) := by
  have hsol := RationalElimination.normalized_correct s.rows hdone hs.independent
    (masses s) (masses_positive input s hs) hs.constraints
  have hsum : (∑ j, masses s j) = (Fintype.card V : ℝ) :=
    Frequency.sum_classMass s.label
  have hreal : (output s w : ℝ) =
      ((Finset.univ.filter (fun v => input v = w)).card : ℝ) / (Fintype.card V : ℝ) := by
    simp only [output, Rat.cast_sum]
    simp_rw [congrFun hsol, hsum]
    rw [← Finset.sum_div]
    unfold masses
    rw [Frequency.classMass_by_origin s.label s.origin input hs.origins w]
  exact_mod_cast hreal

/-- Full correctness after the actual loop: final rank, validity, origins,
and exact solving are all derived, not hypotheses on the final state. -/
theorem execute_correct (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (hU : Fintype.card V ≤ U) (input : V → ℕ) :
    support (execute G hG U input).config = inputSet input ∧
    ∀ w, output (execute G hG U input).config w =
      ((Finset.univ.filter (fun v => input v = w)).card : ℚ) / (Fintype.card V : ℚ) := by
  exact ⟨support_eq_inputs input _ (execute G hG U input).valid,
    output_at_done input _ (execute G hG U input).valid (execute_done G hG U hU input)⟩

theorem execute_round_bound (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (hU : Fintype.card V ≤ U) (input : V → ℕ) (N : ℕ)
    (hpos : ∀ v, 1 ≤ input v) (hN : ∀ v, input v ≤ N) :
    (execute G hG U input).clock ≤
      5 * U * Fintype.card V * Nat.clog 2 (N + 1) +
      11 * U * Fintype.card V * (Fintype.card V - 1) *
        Nat.clog 2 (Fintype.card V + 2) := by
  have hinit := DistinctValues.distinct_round_bound (inputSet input) U N
    (Finset.univ_nonempty.image input)
    (by intro x hx; obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx; exact hpos v)
    (by intro x hx; obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx; exact hN v)
  have hcard : (inputSet input).card ≤ Fintype.card V :=
    Finset.card_image_le.trans_eq Finset.card_univ
  have hinit' : (initial input U).clock ≤
      5 * U * Fintype.card V * Nat.clog 2 (N + 1) :=
    hinit.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (5 * U) hcard))
  have hloop := run_population_cost (advance G hG U) (advance_rank G hG U)
    (11 * U * Fintype.card V * Nat.clog 2 (Fintype.card V + 2))
    (advance_cost G hG U hU) U (initial input U)
  change (execute G hG U input).clock ≤ _ at hloop
  nlinarith

/-- Explicit universal constant in the manuscript's two-term round bound. -/
theorem execute_log_round_bound (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (hU : Fintype.card V ≤ U) (input : V → ℕ) (N : ℕ)
    (hn : 2 ≤ Fintype.card V) (hN2 : 2 ≤ N)
    (hpos : ∀ v, 1 ≤ input v) (hN : ∀ v, input v ≤ N) :
    ((execute G hG U input).clock : ℝ) ≤
      66 * ((U : ℝ) * Fintype.card V * Real.log N +
        (U : ℝ) * (Fintype.card V : ℝ) ^ 2 * Real.log (Fintype.card V)) := by
  exact UpperBounds.frequency_log_bound _ U (Fintype.card V) N hn hN2
    (execute_round_bound G hG U hU input N hpos hN)

end OneBit.InputFrequencyExecution
