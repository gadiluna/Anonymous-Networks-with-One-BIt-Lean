import OneBit.InputFrequencyExecution
import OneBit.Multileader

/-! The complete InputMultiset and Counting reductions, instantiated with
the verified rational InputFrequency execution rather than a frequency oracle. -/
namespace OneBit.MultisetExecution

open scoped BigOperators

variable {V : Type*} [Fintype V] [Nonempty V]

def encoded (input : V → ℕ) (leader : V → Bool) (v : V) : ℕ :=
  Multileader.encode (input v) (leader v)

noncomputable def frequencyState (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (input : V → ℕ) (leader : V → Bool) :=
  InputFrequencyExecution.execute G hG U (encoded input leader)

def population (k : ℕ) (s : FrequencyState.Config V) : ℚ :=
  (k : ℚ) / ∑ z ∈ InputFrequencyExecution.support s,
    if z % 2 = 1 then InputFrequencyExecution.output s z else 0

def count (k : ℕ) (s : FrequencyState.Config V) (a : ℕ) : ℚ :=
  population k s * (InputFrequencyExecution.output s (2 * a) +
    InputFrequencyExecution.output s (2 * a + 1))

def support (s : FrequencyState.Config V) : Finset ℕ :=
  (InputFrequencyExecution.support s).image (fun z => z / 2)

theorem execute_correct (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (hU : Fintype.card V ≤ U) (input : V → ℕ) (leader : V → Bool)
    (k : ℕ) (hk : 0 < k) (hleaders : Multileader.leaderCount leader = (k : ℚ)) :
    let s := (frequencyState G hG U input leader).config
    population k s = (Fintype.card V : ℚ) ∧
      (∀ a, count k s a = ((Finset.univ.filter (fun v => input v = a)).card : ℚ)) ∧
      support s = InputFrequencyExecution.inputSet input := by
  dsimp only
  let s := (frequencyState G hG U input leader).config
  have hfreq := InputFrequencyExecution.execute_correct G hG U hU (encoded input leader)
  have hsupp : InputFrequencyExecution.support s =
      InputFrequencyExecution.inputSet (encoded input leader) := hfreq.1
  have hf : ∀ z, InputFrequencyExecution.output s z =
      Multileader.multiplicity (encoded input leader) z / (Fintype.card V : ℚ) := by
    intro z
    rw [Multileader.multiplicity_eq_card]
    exact hfreq.2 z
  have hmem : ∀ v, encoded input leader v ∈ InputFrequencyExecution.support s := by
    intro v
    rw [hsupp]
    exact InputFrequencyExecution.mem_inputSet _ v
  have hred := Multileader.multileader_correct_population_and_counts input leader
    (InputFrequencyExecution.support s) hmem k hk hleaders
    (InputFrequencyExecution.output s) hf
  refine ⟨hred.1, hred.2, ?_⟩
  change (InputFrequencyExecution.support s).image (fun z => z / 2) = _
  rw [hsupp]
  simp only [InputFrequencyExecution.inputSet, Finset.image_image]
  congr 1
  funext v
  exact Multileader.encode_decode (input v) (leader v)

theorem encoded_log_bound (N : ℕ) (hN : 2 ≤ N) :
    Real.log ((2 * N + 1 : ℕ) : ℝ) ≤ 3 * Real.log N := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0 : ℝ) < N := by linarith
  have hlog : Real.log ((2 * N + 1 : ℕ) : ℝ) ≤ Real.log (4 * (N : ℝ)) := by
    apply Real.log_le_log (by positivity)
    push_cast
    linarith
  rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (ne_of_gt hp)] at hlog
  have hfour : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  have hmono := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hNr
  rw [hfour] at hlog
  linarith

theorem execute_round_bound (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (hU : Fintype.card V ≤ U) (input : V → ℕ) (leader : V → Bool)
    (N : ℕ) (hn : 2 ≤ Fintype.card V) (hN2 : 2 ≤ N)
    (hpos : ∀ v, 1 ≤ input v) (hN : ∀ v, input v ≤ N) :
    ((frequencyState G hG U input leader).clock : ℝ) ≤
      198 * ((U : ℝ) * Fintype.card V * Real.log N +
        (U : ℝ) * (Fintype.card V : ℝ) ^ 2 * Real.log (Fintype.card V)) := by
  have hcost := InputFrequencyExecution.execute_log_round_bound G hG U hU
    (encoded input leader) (2 * N + 1) hn (by omega)
    (fun v => Multileader.encode_positive (input v) (leader v) (hpos v))
    (fun v => Multileader.encode_bound (input v) N (leader v) (hN v))
  have hlog := mul_le_mul_of_nonneg_left (encoded_log_bound N hN2)
    (show 0 ≤ (U : ℝ) * Fintype.card V by positivity)
  have hnlog : 0 ≤ Real.log (Fintype.card V) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ Fintype.card V by omega))
  have hnonneg : 0 ≤ (U : ℝ) * (Fintype.card V : ℝ) ^ 2 *
      Real.log (Fintype.card V) := by positivity
  change ((frequencyState G hG U input leader).clock : ℝ) ≤ _ at hcost
  nlinarith

/-- Counting is the same concrete execution with constant synthetic input. -/
theorem counting_correct (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (hU : Fintype.card V ≤ U) (leader : V → Bool)
    (k : ℕ) (hk : 0 < k) (hleaders : Multileader.leaderCount leader = (k : ℚ)) :
    count k (frequencyState G hG U (fun _ => 1) leader).config 1 =
      (Fintype.card V : ℚ) := by
  have h := (execute_correct G hG U hU (fun _ => 1) leader k hk hleaders).2.1 1
  simpa using h

theorem counting_round_bound (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (hU : Fintype.card V ≤ U) (leader : V → Bool)
    (hn : 2 ≤ Fintype.card V) :
    ((frequencyState G hG U (fun _ => 1) leader).clock : ℝ) ≤
      396 * (U : ℝ) * (Fintype.card V : ℝ) ^ 2 * Real.log (Fintype.card V) := by
  have hcost := execute_round_bound G hG U hU (fun _ => 1) leader 2 hn (by omega)
    (fun _ => by omega) (fun _ => by omega)
  norm_num only [Nat.cast_ofNat] at hcost
  have hnr : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hmono := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hnr
  have hprod := mul_le_mul_of_nonneg_left hmono
    (show 0 ≤ (U : ℝ) * Fintype.card V by positivity)
  have hln : 0 ≤ Real.log (Fintype.card V) := Real.log_nonneg (by linarith)
  have hterm : (U : ℝ) * Fintype.card V * Real.log (Fintype.card V) ≤
      (U : ℝ) * (Fintype.card V : ℝ) ^ 2 * Real.log (Fintype.card V) := by
    have hmul := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ Fintype.card V by linarith)
      (show 0 ≤ (U : ℝ) * Fintype.card V * Real.log (Fintype.card V) by positivity)
    nlinarith
  nlinarith

end OneBit.MultisetExecution
