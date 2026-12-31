import OneBit.FrequencyCommunication
import OneBit.MultisetExecution

/-!
# Physical multiset and counting realizations

Encoding and final normalization are purely local functions. The entire
communication trace is the already verified physical frequency execution
on the locally encoded inputs, starting at round zero.
-/
namespace OneBit.MultisetCommunication

open scoped BigOperators
open OneBit.FrequencyCommunication

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

def localPopulation (k : ℕ) (s : LocalState) : ℚ :=
  (k : ℚ) / ∑ z ∈ localSupport s,
    if z % 2 = 1 then localOutput s z else 0

def localCount (k : ℕ) (s : LocalState) (a : ℕ) : ℚ :=
  localPopulation k s * (localOutput s (2 * a) + localOutput s (2 * a + 1))

def localSupportDecoded (s : LocalState) : Finset ℕ :=
  (localSupport s).image (fun z => z / 2)

/-- Concrete multiset output at every agent, obtained after an actual trace
of one-bit communication with no extra distributed subroutine afterward. -/
theorem multiset_realization (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (hU : Fintype.card V ≤ U) (input : V → ℕ) (leader : V → Bool)
    (k : ℕ) (hk : 0 < k) (hleaders : Multileader.leaderCount leader = (k : ℚ)) :
    let final := snapshot (MultisetExecution.frequencyState G hG U input leader)
    PhysicalTrace G U (initialized G hG U hU (MultisetExecution.encoded input leader)) final ∧
      (∀ v, (final v).r + 1 = (final v).m) ∧
      (∀ v w, (final v).clock = (final w).clock) ∧
      (∀ v, localPopulation k (final v) = (Fintype.card V : ℚ)) ∧
      (∀ v a, localCount k (final v) a =
        ((Finset.univ.filter (fun u => input u = a)).card : ℚ)) ∧
      (∀ v, localSupportDecoded (final v) = InputFrequencyExecution.inputSet input) := by
  have hf := execute_realization G hG U hU (MultisetExecution.encoded input leader)
  have hm := MultisetExecution.execute_correct G hG U hU input leader k hk hleaders
  refine ⟨hf.1, hf.2.1, ?_, ?_, ?_, ?_⟩
  · intro v w
    rfl
  · intro v
    exact hm.1
  · intro v a
    exact hm.2.1 a
  · intro v
    exact hm.2.2

/-- Full physical multiset execution with the manuscript's two-term bound. -/
theorem physical_multiset_correct_and_bounded
    (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (hU : Fintype.card V ≤ U) (input : V → ℕ) (leader : V → Bool)
    (k : ℕ) (hk : 0 < k) (hleaders : Multileader.leaderCount leader = (k : ℚ))
    (N : ℕ) (hn : 2 ≤ Fintype.card V) (hN2 : 2 ≤ N)
    (hpos : ∀ v, 1 ≤ input v) (hN : ∀ v, input v ≤ N) :
    ∃ final : V → LocalState,
      PhysicalTrace G U (initialized G hG U hU (MultisetExecution.encoded input leader)) final ∧
      (∀ v, (final v).r + 1 = (final v).m) ∧
      (∀ v w, (final v).clock = (final w).clock) ∧
      (∀ v, ((final v).clock : ℝ) ≤
        198 * ((U : ℝ) * Fintype.card V * Real.log N +
          (U : ℝ) * (Fintype.card V : ℝ) ^ 2 * Real.log (Fintype.card V))) ∧
      (∀ v, localPopulation k (final v) = (Fintype.card V : ℚ)) ∧
      (∀ v a, localCount k (final v) a =
        ((Finset.univ.filter (fun u => input u = a)).card : ℚ)) ∧
      (∀ v, localSupportDecoded (final v) = InputFrequencyExecution.inputSet input) := by
  have h := multiset_realization G hG U hU input leader k hk hleaders
  refine ⟨snapshot (MultisetExecution.frequencyState G hG U input leader),
    h.1, h.2.1, h.2.2.1, ?_, h.2.2.2⟩
  intro v
  exact MultisetExecution.execute_round_bound G hG U hU input leader N hn hN2 hpos hN

/-- Counting runs the same one-bit program with constant synthetic input,
then uses the known positive number of leader flags to recover population. -/
theorem physical_counting_correct_and_bounded
    (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (hU : Fintype.card V ≤ U) (leader : V → Bool)
    (k : ℕ) (hk : 0 < k) (hleaders : Multileader.leaderCount leader = (k : ℚ))
    (hn : 2 ≤ Fintype.card V) :
    ∃ final : V → LocalState,
      PhysicalTrace G U
        (initialized G hG U hU (MultisetExecution.encoded (fun _ => 1) leader)) final ∧
      (∀ v, (final v).r + 1 = (final v).m) ∧
      (∀ v w, (final v).clock = (final w).clock) ∧
      (∀ v, ((final v).clock : ℝ) ≤
        396 * (U : ℝ) * (Fintype.card V : ℝ) ^ 2 * Real.log (Fintype.card V)) ∧
      (∀ v, localCount k (final v) 1 = (Fintype.card V : ℚ)) := by
  have h := multiset_realization G hG U hU (fun _ => 1) leader k hk hleaders
  refine ⟨snapshot (MultisetExecution.frequencyState G hG U (fun _ => 1) leader),
    h.1, h.2.1, h.2.2.1, ?_, ?_⟩
  · intro v
    exact MultisetExecution.counting_round_bound G hG U hU leader hn
  · intro v
    exact MultisetExecution.counting_correct G hG U hU leader k hk hleaders

end OneBit.MultisetCommunication
