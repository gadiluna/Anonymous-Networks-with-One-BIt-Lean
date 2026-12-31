import OneBit.MultisetCommunication

/-!
# Counting bound valid also for singleton networks

Using log(n+1) makes the finite bound valid for every nonempty population,
including n=1 with a loose known upper bound U>1. This matches the logarithm
used in the manuscript's proof of its Counting corollary.
-/
namespace OneBit.UniformCounting

variable {V : Type*} [Fintype V] [Nonempty V]

/-- A uniform logarithmic bound for the actual concrete Counting execution. -/
theorem execute_round_bound (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (hU : Fintype.card V ≤ U) (leader : V → Bool) :
    ((MultisetExecution.frequencyState G hG U (fun _ => 1) leader).clock : ℝ) ≤
      100 * (U : ℝ) * (Fintype.card V : ℝ) ^ 2 *
        Real.log ((Fintype.card V : ℝ) + 1) := by
  let n := Fintype.card V
  have hn : 1 ≤ n := Fintype.card_pos
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hc := InputFrequencyExecution.execute_round_bound G hG U hU
    (MultisetExecution.encoded (fun _ => 1) leader) 3
    (fun v => Multileader.encode_positive 1 (leader v) (by omega))
    (fun v => Multileader.encode_bound 1 1 (leader v) le_rfl)
  have hfour : Nat.clog 2 (3 + 1) = 2 := by decide
  rw [hfour] at hc
  have hcR : ((MultisetExecution.frequencyState G hG U (fun _ => 1) leader).clock : ℝ) ≤
      5 * (U : ℝ) * n * 2 + 11 * (U : ℝ) * n * (n - 1 : ℕ) *
        (Nat.clog 2 (n + 2) : ℝ) := by exact_mod_cast hc
  have hclog : (Nat.clog 2 (n + 2) : ℝ) ≤ 6 * Real.log ((n : ℝ) + 1) := by
    simpa only [Nat.add_assoc, Nat.reduceAdd, Nat.cast_add, Nat.cast_one] using
      UpperBounds.ceilLog_le_six_log (n + 1) (by omega)
  have hlog : (1 : ℝ) / 2 ≤ Real.log ((n : ℝ) + 1) :=
    LowerBoundScale.log_two_lower.trans (Real.log_le_log (by norm_num) (by linarith))
  have hfirst : 10 * (U : ℝ) * n ≤
      20 * (U : ℝ) * (n : ℝ) ^ 2 * Real.log ((n : ℝ) + 1) := by
    have ha := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 20 * (U : ℝ) * n by positivity)
    have hb := mul_le_mul_of_nonneg_left hnR
      (show 0 ≤ 20 * (U : ℝ) * n * Real.log ((n : ℝ) + 1) by positivity)
    nlinarith
  have hsecond := mul_le_mul_of_nonneg_left hclog
    (show 0 ≤ 11 * (U : ℝ) * n * (n - 1 : ℕ) by positivity)
  have hsub : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
  have hsecond' := mul_le_mul_of_nonneg_left hsub
    (show 0 ≤ 66 * (U : ℝ) * n * Real.log ((n : ℝ) + 1) by positivity)
  have hnonneg : 0 ≤ (U : ℝ) * (n : ℝ) ^ 2 * Real.log ((n : ℝ) + 1) := by positivity
  change _ ≤ 100 * (U : ℝ) * (n : ℝ) ^ 2 * Real.log ((n : ℝ) + 1)
  nlinarith

/-- Correct one-bit Counting with a physical trace and a bound valid for all
nonempty populations; no separate n>=2 assumption is needed. -/
theorem physical_counting_correct_and_bounded [DecidableEq V]
    (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (hU : Fintype.card V ≤ U) (leader : V → Bool)
    (k : ℕ) (hk : 0 < k) (hleaders : Multileader.leaderCount leader = (k : ℚ)) :
    ∃ final : V → FrequencyCommunication.LocalState,
      FrequencyCommunication.PhysicalTrace G U
        (FrequencyCommunication.initialized G hG U hU
          (MultisetExecution.encoded (fun _ => 1) leader)) final ∧
      (∀ v, (final v).r + 1 = (final v).m) ∧
      (∀ v w, (final v).clock = (final w).clock) ∧
      (∀ v, ((final v).clock : ℝ) ≤
        100 * (U : ℝ) * (Fintype.card V : ℝ) ^ 2 *
          Real.log ((Fintype.card V : ℝ) + 1)) ∧
      (∀ v, MultisetCommunication.localCount k (final v) 1 = (Fintype.card V : ℚ)) := by
  have h := MultisetCommunication.multiset_realization G hG U hU (fun _ => 1) leader k hk hleaders
  refine ⟨FrequencyCommunication.snapshot
    (MultisetExecution.frequencyState G hG U (fun _ => 1) leader),
    h.1, h.2.1, h.2.2.1, ?_, ?_⟩
  · intro v
    exact execute_round_bound G hG U hU leader
  · intro v
    exact MultisetExecution.counting_correct G hG U hU leader k hk hleaders

end OneBit.UniformCounting
