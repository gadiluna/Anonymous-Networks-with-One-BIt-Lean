import OneBit.ORBlock
import OneBit.BitRace
import OneBit.DistinctValues

/-!
# Literal distributed DistinctValues execution

Each agent stores its own state and supplies only its own input to send/next.
Communication is the actual Boolean Flood implementation. One transition is
one completed U−1-round Flood block, with its true offset in the graph schedule.
-/
namespace OneBit.DistinctExecution

inductive State where
  | discover (ell : ℕ)
  | guard (ell : ℕ) (found : Finset ℕ) (remaining : Bool)
  | scan (ell bits : ℕ) (found : Finset ℕ) (remaining candidate : Bool) (value : ℕ)
  | done (found : Finset ℕ)
  deriving DecidableEq

/-- Finishing the zero remaining bit positions requires only local work. -/
def finishOrScan (ell bits : ℕ) (found : Finset ℕ) (remaining candidate : Bool)
    (value : ℕ) : State :=
  if bits = 0 then .guard ell (insert value found) (remaining && !candidate)
  else .scan ell bits found remaining candidate value

/-- The local predicate supplied to the next Flood call. -/
def send (x : ℕ) : State → Bool
  | .discover ell => decide (2 ^ ell ≤ x)
  | .guard _ _ remaining => remaining
  | .scan _ bits _ _ candidate _ => candidate && x.testBit (bits - 1)
  | .done _ => false

/-- The literal local assignments performed after the returned Flood bit. -/
def nextLocal (x : ℕ) (s : State) (answer : Bool) : State :=
  match s with
  | .discover ell => if answer then .discover (ell + 1) else .guard ell ∅ true
  | .guard ell found remaining =>
      if answer then finishOrScan ell ell found remaining remaining 0 else .done found
  | .scan ell bits found remaining candidate value =>
      let candidate' := candidate && (if answer then x.testBit (bits - 1) else true)
      let value' := value + (if answer then 2 ^ (bits - 1) else 0)
      finishOrScan ell (bits - 1) found remaining candidate' value'
  | .done found => .done found

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A physical block executes all local sends, Flood's neighbor propagation,
and all local post-call assignments. No aggregate input data is read here. -/
noncomputable def block (G : ℕ → SimpleGraph V) (U start : ℕ) (x : V → ℕ)
    (s : V → State) : V → State := fun v =>
  nextLocal (x v) (s v) (ORBlock.response G U start (fun w => send (x w) (s w)) v)

/-- Deterministic finite execution. Fuel is an observation horizon for this
semantics, not a parameter of the local algorithm. -/
noncomputable def runBlocks (G : ℕ → SimpleGraph V) (U : ℕ) (x : V → ℕ) :
    ℕ → (V → State) → ℕ → (V → State)
  | _, s, 0 => s
  | start, s, k + 1 => runBlocks G U x (start + (U - 1)) (block G U start x s) k

omit [DecidableEq V] in
theorem runBlocks_add (G : ℕ → SimpleGraph V) (U : ℕ) (x : V → ℕ)
    (start : ℕ) (s : V → State) (a b : ℕ) :
    runBlocks G U x start s (a + b) =
      runBlocks G U x (start + a * (U - 1)) (runBlocks G U x start s a) b := by
  induction a generalizing start s with
  | zero => simp [runBlocks]
  | succ a ih =>
      rw [Nat.succ_add, runBlocks, ih, runBlocks]
      congr 1
      ring

/-- Set-level configurations are proof invariants, never operational inputs. -/
def ready (x : V → ℕ) (ell : ℕ) (found W : Finset ℕ) : V → State :=
  fun v => .guard ell found (decide (x v ∈ W))

def racing (x : V → ℕ) (ell b : ℕ) (found W C : Finset ℕ) (y : ℕ) : V → State :=
  fun v => finishOrScan ell b found (decide (x v ∈ W)) (decide (x v ∈ C)) y

def finished (I : Finset ℕ) : V → State := fun _ => .done I

def inputs (x : V → ℕ) : Finset ℕ := Finset.univ.image x

/-- A set of currently possible values has a real holder for every element. -/
def Supported (x : V → ℕ) (W : Finset ℕ) : Prop := W ⊆ inputs x

omit [DecidableEq V] in
theorem supported_exists_iff (x : V → ℕ) (W : Finset ℕ) (hW : Supported x W)
    (p : ℕ → Prop) : (∃ v, x v ∈ W ∧ p (x v)) ↔ ∃ a ∈ W, p a := by
  constructor
  · rintro ⟨v, hv, hp⟩; exact ⟨x v, hv, hp⟩
  · rintro ⟨a, ha, hp⟩
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (hW ha)
    exact ⟨v, by simpa [hv] using ha, by simpa [hv] using hp⟩

/-- Under connectivity, the physical block equals the common-OR specification
while every update still runs the same purely local code. -/
theorem block_eq (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (hU : Fintype.card V ≤ U) (start : ℕ) (x : V → ℕ) (s : V → State) :
    block G U start x s = fun v => nextLocal (x v) (s v)
      (ORBlock.answer (fun w => send (x w) (s w))) := by
  funext v
  exact congrArg (nextLocal (x v) (s v))
    (ORBlock.response_eq_answer G hG U start hU _ v)

section Correctness

variable (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
  (U : ℕ) (hU : Fintype.card V ≤ U) (x : V → ℕ)

omit [DecidableEq V] in
@[simp] theorem mem_inputs (v : V) : x v ∈ inputs x := by simp [inputs]

omit [DecidableEq V] in
theorem answer_membership (W : Finset ℕ) (hW : Supported x W) :
    ORBlock.answer (fun v => decide (x v ∈ W)) = decide W.Nonempty := by
  classical
  apply Bool.eq_iff_iff.mpr
  simp only [ORBlock.answer, decide_eq_true_eq]
  constructor
  · rintro ⟨v, hv⟩; exact ⟨x v, hv⟩
  · rintro ⟨a, ha⟩
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (hW ha)
    exact ⟨v, ha⟩

omit [DecidableEq V] in
theorem answer_bit (C : Finset ℕ) (hC : Supported x C) (b : ℕ) :
    ORBlock.answer (fun v => decide (x v ∈ C) && (x v).testBit b) =
      decide (BitRace.high b C).Nonempty := by
  classical
  apply Bool.eq_iff_iff.mpr
  simp only [ORBlock.answer, decide_eq_true_eq, Bool.and_eq_true]
  constructor
  · rintro ⟨v, hv, hb⟩
    exact ⟨x v, Finset.mem_filter.mpr ⟨hv, hb⟩⟩
  · rintro ⟨a, ha⟩
    obtain ⟨haC, hb⟩ := Finset.mem_filter.mp ha
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (hC haC)
    exact ⟨v, haC, hb⟩

include hG hU

theorem block_discover_true (start ell : ℕ) (he : ∃ v, 2 ^ ell ≤ x v) :
    block G U start x (fun _ => .discover ell) = fun _ => .discover (ell + 1) := by
  rw [block_eq G hG U hU]
  funext v
  simp [send, nextLocal, ORBlock.answer, he]

theorem block_discover_false (start ell : ℕ) (he : ∀ v, x v < 2 ^ ell) :
    block G U start x (fun _ => .discover ell) = ready x ell ∅ (inputs x) := by
  have hno : ¬∃ v, 2 ^ ell ≤ x v := by rintro ⟨v, hv⟩; have := he v; omega
  rw [block_eq G hG U hU]
  funext v
  simp [send, nextLocal, ORBlock.answer, hno, ready]

theorem block_guard_true (start ell : ℕ) (found W : Finset ℕ)
    (hW : Supported x W) (hne : W.Nonempty) :
    block G U start x (ready x ell found W) = racing x ell ell found W W 0 := by
  rw [block_eq G hG U hU]
  change (fun v => nextLocal (x v) (.guard ell found (decide (x v ∈ W)))
    (ORBlock.answer (fun w => decide (x w ∈ W)))) = _
  rw [answer_membership x W hW]
  simp [hne, nextLocal]
  rfl

theorem block_guard_empty (start ell : ℕ) (found : Finset ℕ) :
    block G U start x (ready x ell found ∅) = finished found := by
  rw [block_eq G hG U hU]
  funext v
  simp [ready, send, nextLocal, ORBlock.answer, finished]

theorem block_racing (start ell b : ℕ) (found W C : Finset ℕ) (y : ℕ)
    (hC : Supported x C) :
    block G U start x (racing x ell (b + 1) found W C y) =
      if (BitRace.high b C).Nonempty then
        racing x ell b found W (BitRace.high b C) (y + 2 ^ b)
      else racing x ell b found W C y := by
  rw [block_eq G hG U hU]
  simp only [racing, finishOrScan, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
    if_false, send, Nat.add_sub_cancel]
  rw [answer_bit x C hC b]
  split_ifs with hh
  · funext v
    have hb : (decide (x v ∈ C) && (x v).testBit b) = decide (x v ∈ BitRace.high b C) := by
      simp [BitRace.high, Bool.decide_and]
    simp only [nextLocal, Nat.add_sub_cancel, decide_eq_true_eq, if_pos hh]
    rw [hb]
    rfl
  · funext v
    simp [nextLocal, hh, racing, finishOrScan]

theorem scan_execution (start ell b : ℕ) (found W C : Finset ℕ) (y : ℕ)
    (hC : Supported x C) :
    runBlocks G U x start (racing x ell b found W C y) b =
      racing x ell 0 found W (BitRace.scan b C).2 (y + (BitRace.scan b C).1) := by
  induction b generalizing start C y with
  | zero => simp [runBlocks, BitRace.scan]
  | succ b ih =>
      rw [runBlocks, block_racing G hG U hU x start ell b found W C y hC]
      by_cases hh : (BitRace.high b C).Nonempty
      · rw [if_pos hh]
        have hH : Supported x (BitRace.high b C) :=
          fun _ ha => hC (Finset.mem_filter.mp ha).1
        rw [ih _ _ _ hH]
        simp [BitRace.scan, hh, Nat.add_assoc]
      · rw [if_neg hh, ih _ _ _ hC]
        simp [BitRace.scan, hh]

omit hG hU [Fintype V] [DecidableEq V] in
theorem racing_finished (ell : ℕ) (found W : Finset ℕ) (y : ℕ) :
    racing x ell 0 found W {y} y = ready x ell (insert y found) (W.erase y) := by
  funext v
  simp [racing, finishOrScan, ready, Finset.mem_erase, Bool.and_comm, Bool.decide_and]

theorem extraction_iteration (start ell : ℕ) (found W : Finset ℕ)
    (hW : Supported x W) (hne : W.Nonempty) (hbound : ∀ a ∈ W, a < 2 ^ ell) :
    runBlocks G U x start (ready x ell found W) (ell + 1) =
      ready x ell (insert (BitRace.scan ell W).1 found) (W.erase (BitRace.scan ell W).1) := by
  have he : ell + 1 = 1 + ell := by omega
  rw [he, runBlocks_add]
  simp only [runBlocks, Nat.one_mul]
  rw [block_guard_true G hG U hU x start ell found W hW hne]
  rw [scan_execution G hG U hU x (start + (U - 1)) ell ell found W W 0 hW]
  simp only [Nat.zero_add, (BitRace.scan_spec ell W hne hbound).2.2]
  exact racing_finished x ell found W _

theorem extraction_penultimate (start ell : ℕ) (found W : Finset ℕ)
    (hW : Supported x W) (hbound : ∀ a ∈ W, a < 2 ^ ell) :
    runBlocks G U x start (ready x ell found W) (W.card * (ell + 1)) =
      ready x ell (found ∪ W) ∅ := by
  induction hq : W.card generalizing start found W with
  | zero =>
      have hEmpty : W = ∅ := Finset.card_eq_zero.mp hq
      simp [hEmpty, runBlocks]
  | succ q ih =>
      have hne : W.Nonempty := Finset.card_pos.mp (by omega)
      let y := (BitRace.scan ell W).1
      have hy : y ∈ W := (BitRace.scan_spec ell W hne hbound).1
      have hcard : (W.erase y).card = q := by
        have := Finset.card_erase_add_one hy
        omega
      have hs : Supported x (W.erase y) := fun _ ha => hW (Finset.mem_of_mem_erase ha)
      have hb : ∀ a ∈ W.erase y, a < 2 ^ ell :=
        fun a ha => hbound a (Finset.mem_of_mem_erase ha)
      have hcount : (q + 1) * (ell + 1) = (ell + 1) + q * (ell + 1) := by ring
      rw [hcount, runBlocks_add, extraction_iteration G hG U hU x start ell found W hW hne hbound]
      rw [ih _ _ _ hs hb hcard]
      have hunion : insert y found ∪ W.erase y = found ∪ W := by
        ext a
        constructor
        · intro ha
          rcases Finset.mem_union.mp ha with hf | hw
          · rcases Finset.mem_insert.mp hf with rfl | hf
            · exact Finset.mem_union_right _ hy
            · exact Finset.mem_union_left _ hf
          · exact Finset.mem_union_right _ (Finset.mem_of_mem_erase hw)
        · intro ha
          rcases Finset.mem_union.mp ha with hf | hw
          · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hf)
          · by_cases he : a = y
            · subst a
              exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
            · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨he, hw⟩)
      rw [hunion]

theorem discovery_execution (start ell k : ℕ)
    (hyes : ∀ j < k, ∃ v, 2 ^ (ell + j) ≤ x v)
    (hno : ∀ v, x v < 2 ^ (ell + k)) :
    runBlocks G U x start (fun _ => .discover ell) (k + 1) =
      ready x (ell + k) ∅ (inputs x) := by
  induction k generalizing start ell with
  | zero =>
      simpa only [runBlocks, Nat.add_zero] using
        block_discover_false G hG U hU x start ell (by simpa using hno)
  | succ k ih =>
      have hy : ∃ v, 2 ^ ell ≤ x v := by simpa using hyes 0 (by omega)
      rw [runBlocks, block_discover_true G hG U hU x start ell hy]
      have hy' : ∀ j < k, ∃ v, 2 ^ (ell + 1 + j) ≤ x v := by
        intro j hj
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using hyes (j + 1) (by omega)
      have hn' : ∀ v, x v < 2 ^ (ell + 1 + k) := by
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using hno
      rw [ih _ _ hy' hn']
      have hc : ell + 1 + k = ell + (k + 1) := by omega
      rw [hc]

/-- The initially common control location; no maximum or bit bound is supplied. -/
def initial : V → State := fun _ => .discover 0

/-- These two quantities describe the execution in proofs only. -/
def bitLength (x : V → ℕ) : ℕ := Nat.clog 2 ((inputs x).sup id + 1)

def penultimate (x : V → ℕ) : ℕ :=
  bitLength x + 1 + (inputs x).card * (bitLength x + 1)

omit hU [DecidableEq V] in
theorem inputs_nonempty : (inputs x).Nonempty := by
  letI : Nonempty V := (hG 0).nonempty
  obtain ⟨v⟩ := ‹Nonempty V›
  exact ⟨x v, mem_inputs x v⟩

omit hU [DecidableEq V] in
theorem discovered_tests :
    (∀ j < bitLength x, ∃ v, 2 ^ j ≤ x v) ∧
      (∀ a ∈ inputs x, a < 2 ^ bitLength x) := by
  obtain ⟨a, ha, hmax⟩ := Finset.exists_mem_eq_sup (inputs x) (inputs_nonempty G hG x) id
  obtain ⟨v, _, hv⟩ := Finset.mem_image.mp ha
  constructor
  · intro j hj
    refine ⟨v, ?_⟩
    have hh := (DistinctValues.discovered_length ((inputs x).sup id)).2 j hj
    simpa only [hmax, id_eq, hv] using hh
  · intro a ha
    exact lt_of_le_of_lt (Finset.le_sup (f := id) ha)
      (DistinctValues.discovered_length ((inputs x).sup id)).1

theorem run_penultimate (start : ℕ) :
    runBlocks G U x start initial (penultimate x) =
      ready x (bitLength x) (inputs x) ∅ := by
  obtain ⟨hyes, hno⟩ := discovered_tests G hG x
  unfold penultimate
  rw [runBlocks_add]
  have hd := discovery_execution G hG U hU x start 0 (bitLength x)
    (by simpa using hyes) (by simpa using fun v => hno (x v) (mem_inputs x v))
  change runBlocks G U x _ (runBlocks G U x start (fun _ => .discover 0) _) _ = _
  rw [hd]
  simp only [Nat.zero_add]
  rw [extraction_penultimate G hG U hU x _ _ ∅ (inputs x) (fun _ ha => ha) hno]
  simp only [Finset.empty_union]

theorem run_complete (start : ℕ) :
    runBlocks G U x start initial (penultimate x + 1) = finished (inputs x) := by
  rw [runBlocks_add, run_penultimate G hG U hU x start]
  simp only [runBlocks]
  exact block_guard_empty G hG U hU x _ _ _

omit hG hU [DecidableEq V] in
theorem runBlocks_preserves_done (start : ℕ) (s : V → State) (k : ℕ)
    (v : V) (I : Finset ℕ) (hdone : s v = .done I) :
    runBlocks G U x start s k v = .done I := by
  induction k generalizing start s with
  | zero => exact hdone
  | succ k ih =>
      apply ih
      simp only [block, hdone, nextLocal]

/-- No individual agent returns before the final failed extraction guard.
This is stronger than merely showing that all agents are done at a bound. -/
theorem no_early_return (start j : ℕ) (hj : j ≤ penultimate x) (v : V) (I : Finset ℕ) :
    runBlocks G U x start initial j v ≠ .done I := by
  intro hearly
  have hlater := runBlocks_preserves_done G U x
    (start + j * (U - 1)) (runBlocks G U x start initial j)
    (penultimate x - j) v I hearly
  rw [← runBlocks_add, Nat.add_sub_of_le hj, run_penultimate G hG U hU x start] at hlater
  simp only [ready] at hlater
  contradiction

end Correctness

/-- Termination is local: a returned set is stored in a done control state. -/
def AllDone (s : V → State) : Prop := ∀ v, ∃ I, s v = .done I

def stateOutput : State → Finset ℕ
  | .done I => I
  | _ => ∅

/-- Denotation of the first completed execution. The search predicate is the
local terminal control state; it has no maximum, cardinality, or time bound. -/
noncomputable def terminationIndex (G : ℕ → SimpleGraph V) (U start : ℕ) (x : V → ℕ) : ℕ := by
  classical
  exact if h : ∃ k, AllDone (runBlocks G U x start initial k) then Nat.find h else 0

structure Result (V : Type*) where
  rounds : ℕ
  output : V → Finset ℕ

/-- Returned values and actual round duration of the physical procedure. -/
noncomputable def call (G : ℕ → SimpleGraph V) (U start : ℕ) (x : V → ℕ) : Result V where
  rounds := (U - 1) * terminationIndex G U start x
  output := fun v => stateOutput
    (runBlocks G U x start initial (terminationIndex G U start x) v)

theorem terminationIndex_eq (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (hU : Fintype.card V ≤ U) (start : ℕ) (x : V → ℕ) :
    terminationIndex G U start x = penultimate x + 1 := by
  classical
  have hdone : AllDone (runBlocks G U x start initial (penultimate x + 1)) := by
    rw [run_complete G hG U hU x start]
    exact fun _ => ⟨inputs x, rfl⟩
  have he : ∃ k, AllDone (runBlocks G U x start initial k) := ⟨_, hdone⟩
  rw [terminationIndex, dif_pos he]
  apply (Nat.find_eq_iff he).mpr
  refine ⟨hdone, ?_⟩
  intro j hj hall
  letI : Nonempty V := (hG 0).nonempty
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨I, hI⟩ := hall v
  exact no_early_return G hG U hU x start j (by omega) v I hI

/-- Every agent's first return is at the same block, without terminal padding. -/
theorem call_synchronized (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (hU : Fintype.card V ≤ U) (start : ℕ) (x : V → ℕ) :
    (∀ v, runBlocks G U x start initial (terminationIndex G U start x) v =
      .done (inputs x)) ∧
    (∀ j < terminationIndex G U start x, ∀ v I,
      runBlocks G U x start initial j v ≠ .done I) := by
  rw [terminationIndex_eq G hG U hU start x]
  constructor
  · intro v
    rw [run_complete G hG U hU x start]
    rfl
  · intro j hj v I
    exact no_early_return G hG U hU x start j (by omega) v I

theorem call_outputs (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (hU : Fintype.card V ≤ U) (start : ℕ) (x : V → ℕ) (v : V) :
    (call G U start x).output v = inputs x := by
  simp only [call, (call_synchronized G hG U hU start x).1 v, stateOutput]

/-- Exact number of rounds, including discovery and the last failed guard. -/
theorem call_rounds (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (hU : Fintype.card V ≤ U) (start : ℕ) (x : V → ℕ) :
    (call G U start x).rounds =
      (U - 1) * (DistinctValues.distinctWithCost (inputs x)).2 := by
  simp only [call, terminationIndex_eq G hG U hU start x,
    (DistinctValues.distinctWithCost_spec (inputs x)).2.2, penultimate, bitLength]
  ring

/-- A concrete `O(U q log M)` bound for the actual physical first-return time. -/
theorem call_round_bound (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (hU : Fintype.card V ≤ U) (start : ℕ) (x : V → ℕ) (M : ℕ)
    (hpositive : ∀ v, 1 ≤ x v) (hbound : ∀ v, x v ≤ M) :
    (call G U start x).rounds ≤ 5 * U * (inputs x).card * Nat.clog 2 (M + 1) := by
  rw [call_rounds G hG U hU start x]
  apply DistinctValues.distinct_round_bound _ U M (inputs_nonempty G hG x)
  · intro a ha
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp ha
    exact hpositive v
  · intro a ha
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp ha
    exact hbound v

end OneBit.DistinctExecution
