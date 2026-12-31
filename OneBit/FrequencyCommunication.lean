import OneBit.InputFrequencyExecution
import OneBit.ConstraintExecution

/-!
# Physical distributed realization of InputFrequency

The execution relation below is phrased in individual local states. Each
communication step sends the local test bit, reads anonymous incoming counts,
executes all DistinctValues calls in sequence, and constructs the new local
arrays from the finite sets actually returned to that agent. The semantic
frequency configuration is used only to prove that this physical trace has
its expected result; it is not an extra input to an agent's transition.
-/
namespace OneBit.FrequencyCommunication

open scoped BigOperators
open OneBit.FrequencyState OneBit.FrequencyLoop OneBit.CompactRefinement

/-- A single agent's complete data between subroutine calls. It contains
only that agent's compact label, together with its local copies of arrays. -/
structure LocalState where
  m : ℕ
  r : ℕ
  label : Fin m
  origin : Fin m → ℕ
  rows : Fin r → Fin m → ℚ
  clock : ℕ

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

def common (m r clock : ℕ) (labels : V → Fin m) (origin : Fin m → ℕ)
    (rows : Fin r → Fin m → ℚ) : V → LocalState :=
  fun v => ⟨m, r, labels v, origin, rows, clock⟩

def snapshot {input : V → ℕ} (s : Checked input) : V → LocalState :=
  common s.config.m s.config.r s.clock s.config.label s.config.origin s.config.rows

/-- Local initialization after receiving a set. -/
def localInitial (I : Finset ℕ) (x : ℕ) (hx : x ∈ I) (clock : ℕ) : LocalState :=
  ⟨I.card, 0, initialLabel I x hx, initialOrigin I, Fin.elim0, clock⟩

/-- This transition has no population state or graph argument. It uses only
an agent's own observation and label and the locally decoded returned table. -/
def localUpdate {m r : ℕ} (C : Table m) (oldLabel : Fin m) (obs : ℕ)
    (hobs : obs ∈ C.counts oldLabel) (origin : Fin m → ℕ)
    (rows : Fin r → Fin m → ℚ) (S : Finset (Fin m)) (clock : ℕ) : LocalState where
  m := C.size
  r := r + 1
  label := C.label oldLabel obs hobs
  origin j := origin (C.parent j)
  rows := materializeRows (C.orderedRows rows S)
  clock := clock

omit [Fintype V] [DecidableEq V] [Nonempty V] in
theorem localUpdate_congr {m r : ℕ} {C D : Table m} (hCD : C = D)
    (oldLabel : Fin m) (obs : ℕ) (hc : obs ∈ C.counts oldLabel)
    (hd : obs ∈ D.counts oldLabel) (origin : Fin m → ℕ)
    (rows : Fin r → Fin m → ℚ) (S : Finset (Fin m)) (clock : ℕ) :
    localUpdate C oldLabel obs hc origin rows S clock =
      localUpdate D oldLabel obs hd origin rows S clock := by
  cases hCD
  rfl

/-- Read the two incoming counts from the one-bit test round. -/
noncomputable def testObservation {m : ℕ} (G : SimpleGraph V)
    (labels : V → Fin m) (S : Finset (Fin m)) : V → ℕ := fun v =>
  selectOpposite (labels v) S (received G (testBit labels S) false v)
    (received G (testBit labels S) true v)

omit [DecidableEq V] [Nonempty V] in
theorem testObservation_eq {m : ℕ} (G : SimpleGraph V)
    (labels : V → Fin m) (S : Finset (Fin m)) :
    testObservation G labels S = oppositeCount G labels (↑S) := by
  funext v
  exact testRound_observation G labels S v

/-- An actual physical ConstraintRound transition. Common arrays in the
premise express synchronized copies in the input local states. The output
tables are constrained to be exactly the decoding of each agent's returned
sets, with its own observed count used to determine its own new label. -/
def PhysicalStep (G : ℕ → SimpleGraph V) (U : ℕ)
    (before after : V → LocalState) : Prop :=
  ∃ (m r clock : ℕ) (labels : V → Fin m) (origin : Fin m → ℕ)
      (rows : Fin r → Fin m → ℚ),
    before = common m r clock labels origin rows ∧ r + 1 < m ∧
    let S := RationalElimination.chooseProgressSet rows
    let obs := testObservation (G clock) labels S
    let calls := ConstraintExecution.runCalls G U clock labels obs m
    ∃ (C : V → Table m) (hobs : ∀ v, obs v ∈ (C v).counts (labels v)),
      (∀ v, (C v).counts = decodedCounts (fun x => calls.returned x v)) ∧
      after = fun v => localUpdate (C v) (labels v) (obs v) (hobs v)
        origin rows S calls.clock

/-- The initial invocation is the literal distributed DistinctValues call;
its results are consumed independently by each receiving agent. -/
noncomputable def initialized (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (hU : Fintype.card V ≤ U) (input : V → ℕ) (v : V) : LocalState :=
  localInitial ((DistinctExecution.call G U 0 input).output v) (input v)
    (by rw [DistinctExecution.call_outputs G hG U hU]; exact DistinctExecution.mem_inputs input v)
    (DistinctExecution.call G U 0 input).rounds

omit [Nonempty V] in
theorem initialized_eq (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (hU : Fintype.card V ≤ U) (input : V → ℕ) :
    initialized G hG U hU input = snapshot (InputFrequencyExecution.initial input U) := by
  funext v
  unfold initialized
  simp only [DistinctExecution.call_outputs G hG U hU, DistinctExecution.call_rounds G hG U hU]
  rfl

omit [Nonempty V] in
/-- The concrete semantic refinement is exactly the local physical step,
including the real test graph, sequential call starts, and return clock. -/
theorem advance_physical (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (hU : Fintype.card V ≤ U) {input : V → ℕ}
    (s : Checked input) (h : s.config.r + 1 < s.config.m) :
    PhysicalStep G U (snapshot s) (snapshot (InputFrequencyExecution.advance G hG U s h)) := by
  refine ⟨s.config.m, s.config.r, s.clock, s.config.label, s.config.origin,
    s.config.rows, rfl, h, ?_⟩
  dsimp only
  rw [testObservation_eq]
  let S := RationalElimination.chooseProgressSet s.config.rows
  let obs := oppositeCount (G s.clock) s.config.label (↑S)
  let C := ConstraintExecution.executedTable G hG U hU s.clock
    s.config.label obs s.valid.compact
  have hC (v : V) : C v = fromObservations s.config.label obs s.valid.compact :=
    ConstraintExecution.executedTable_eq G hG U hU s.clock _ _ _ v
  have hm (v : V) : obs v ∈ (C v).counts (s.config.label v) := by
    rw [hC v]
    exact (mem_observedCounts s.config.label obs _ _).mpr ⟨v, rfl, rfl⟩
  refine ⟨C, hm, ?_, ?_⟩
  · intro v
    rfl
  · rw [ConstraintExecution.runCalls_clock G hG U hU]
    funext v
    rw [localUpdate_congr (hC v) _ _ _
      ((mem_observedCounts s.config.label obs _ _).mpr ⟨v, rfl, rfl⟩) _ _ _ _]
    rfl

/-- Concatenation of actual local communication steps. There are no stuttering
constructors after a false loop guard and no oracle-labelled transitions. -/
inductive PhysicalTrace (G : ℕ → SimpleGraph V) (U : ℕ) :
    (V → LocalState) → (V → LocalState) → Prop where
  | refl (s) : PhysicalTrace G U s s
  | cons {a b c} : PhysicalStep G U a b → PhysicalTrace G U b c → PhysicalTrace G U a c

omit [DecidableEq V] [Nonempty V] in
/-- In every proper trace step each individual agent takes the same true
loop guard. Thus no individual agent can stop before a recorded next step. -/
theorem PhysicalStep.all_continue {G : ℕ → SimpleGraph V} {U : ℕ}
    {before after : V → LocalState} (hstep : PhysicalStep G U before after) :
    ∀ v, (before v).r + 1 < (before v).m := by
  obtain ⟨m, r, clock, labels, origin, rows, rfl, hguard, _⟩ := hstep
  exact fun _ => hguard

omit [DecidableEq V] [Nonempty V] in
/-- Common return-and-invoke timing is preserved by each physical step. -/
theorem PhysicalStep.common_clocks {G : ℕ → SimpleGraph V} {U : ℕ}
    {before after : V → LocalState} (hstep : PhysicalStep G U before after) :
    (∀ v w, (before v).clock = (before w).clock) ∧
      (∀ v w, (after v).clock = (after w).clock) := by
  obtain ⟨m, r, clock, labels, origin, rows, rfl, _, C, hobs, _, rfl⟩ := hstep
  exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

omit [Nonempty V] in
/-- The unrolled loop has a physical realization for every horizon. The
known population bound is subsequently used only to prove final halting. -/
theorem run_physical (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (hU : Fintype.card V ≤ U) {input : V → ℕ}
    (fuel : ℕ) (s : Checked input) :
    PhysicalTrace G U (snapshot s)
      (snapshot (FrequencyLoop.run (InputFrequencyExecution.advance G hG U) fuel s)) := by
  induction fuel generalizing s with
  | zero => exact .refl _
  | succ fuel ih =>
    simp only [FrequencyLoop.run]
    split_ifs with h
    · exact .cons (advance_physical G hG U hU s h) (ih _)
    · exact .refl _

/-- Exact rational postprocessing, performed on the final local array. -/
def localOutput (s : LocalState) : ℕ → ℚ :=
  let q := RationalElimination.normalizedSolution s.rows
  fun w => ∑ j ∈ Finset.univ.filter (fun j => s.origin j = w), q j

def localSupport (s : LocalState) : Finset ℕ := Finset.univ.image s.origin

/-- Complete local execution certificate. The initial sets are real returned
messages; each transition is physical; final output, halting and the exact
clock agree at every agent with the verified semantic loop. -/
theorem execute_realization (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (hU : Fintype.card V ≤ U) (input : V → ℕ) :
    let final := snapshot (InputFrequencyExecution.execute G hG U input)
    PhysicalTrace G U (initialized G hG U hU input) final ∧
      (∀ v, (final v).r + 1 = (final v).m) ∧
      (∀ v, (final v).clock = (InputFrequencyExecution.execute G hG U input).clock) ∧
      (∀ v, localSupport (final v) = InputFrequencyExecution.inputSet input) ∧
      (∀ v w, localOutput (final v) w =
        ((Finset.univ.filter (fun u => input u = w)).card : ℚ) / (Fintype.card V : ℚ)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [initialized_eq]
    exact run_physical G hG U hU U _
  · intro v
    exact InputFrequencyExecution.execute_done G hG U hU input
  · intro v
    rfl
  · intro v
    exact (InputFrequencyExecution.execute_correct G hG U hU input).1
  · intro v w
    exact (InputFrequencyExecution.execute_correct G hG U hU input).2 w

/-- Full physical correctness and the explicit bound, with no correctness,
rank, synchronization or returned-value assumptions on the final state. -/
theorem physical_frequency_correct_and_bounded
    (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (hU : Fintype.card V ≤ U) (input : V → ℕ) (N : ℕ)
    (hpos : ∀ v, 1 ≤ input v) (hN : ∀ v, input v ≤ N) :
    ∃ final : V → LocalState,
      PhysicalTrace G U (initialized G hG U hU input) final ∧
      (∀ v, (final v).r + 1 = (final v).m) ∧
      (∀ v w, (final v).clock = (final w).clock) ∧
      (∀ v, (final v).clock ≤
        5 * U * Fintype.card V * Nat.clog 2 (N + 1) +
        11 * U * Fintype.card V * (Fintype.card V - 1) *
          Nat.clog 2 (Fintype.card V + 2)) ∧
      (∀ v, localSupport (final v) = InputFrequencyExecution.inputSet input) ∧
      (∀ v w, localOutput (final v) w =
        ((Finset.univ.filter (fun u => input u = w)).card : ℚ) / (Fintype.card V : ℚ)) := by
  have h := execute_realization G hG U hU input
  refine ⟨snapshot (InputFrequencyExecution.execute G hG U input), h.1, h.2.1,
    ?_, ?_, h.2.2.2.1, h.2.2.2.2⟩
  · intro v w
    exact (h.2.2.1 v).trans (h.2.2.1 w).symm
  · intro v
    rw [h.2.2.1 v]
    exact InputFrequencyExecution.execute_round_bound G hG U hU input N hpos hN

end OneBit.FrequencyCommunication
