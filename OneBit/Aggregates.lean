import OneBit.MultisetCommunication

/-!
# Local functions of the input multiset and frequencies

For each fixed output type, the same completed communication trace serves
every local evaluator. An evaluator receives just the recovered multiset or
the frequency table (finite support and exact rational lookup). The theorems
establish equality of results and count communication rounds. They do not
assert computability of an arbitrary Lean function or bound its local cost.
To implement a particular aggregate one supplies a terminating local evaluator.
-/
namespace OneBit.Aggregates

open OneBit.FrequencyCommunication OneBit.MultisetCommunication

variable {V β : Type*} [Fintype V]

/-- One occurrence per agent, including all duplicates. -/
def inputMultiset (input : V → ℕ) : Multiset ℕ :=
  ∑ v, ({input v} : Multiset ℕ)

/-- The protocol stores counts in rational form. On a correct final state
each is a natural number with denominator one. -/
def localMultiset (k : ℕ) (s : LocalState) : Multiset ℕ :=
  ∑ a ∈ localSupportDecoded s, (localCount k s a).num.toNat • ({a} : Multiset ℕ)

theorem localMultiset_eq (k : ℕ) (s : LocalState) (input : V → ℕ)
    (hs : localSupportDecoded s = InputFrequencyExecution.inputSet input)
    (hc : ∀ a, localCount k s a = ((Finset.univ.filter (fun v => input v = a)).card : ℚ)) :
    localMultiset k s = inputMultiset input := by
  simp only [localMultiset, hs, hc, Rat.num_natCast, Int.toNat_natCast,
    InputFrequencyExecution.inputSet, inputMultiset]
  exact (Finset.sum_comp (s := Finset.univ) (fun a => ({a} : Multiset ℕ)) input).symm

def inputFrequency (input : V → ℕ) (a : ℕ) : ℚ :=
  ((Finset.univ.filter (fun v => input v = a)).card : ℚ) / (Fintype.card V : ℚ)

/-- The arithmetic mean uses only distinct values and their frequencies. -/
def mean (support : Finset ℕ) (freq : ℕ → ℚ) : ℚ :=
  ∑ a ∈ support, (a : ℚ) * freq a

theorem mean_eq_average (input : V → ℕ) :
    mean (InputFrequencyExecution.inputSet input) (inputFrequency input) =
      (∑ v, (input v : ℚ)) / (Fintype.card V : ℚ) := by
  rw [Finset.sum_comp (s := Finset.univ) (fun a : ℕ => (a : ℚ)) input, Finset.sum_div]
  unfold mean InputFrequencyExecution.inputSet inputFrequency
  apply Finset.sum_congr rfl
  intro a _
  rw [nsmul_eq_mul, ← mul_div_assoc, mul_comm]

/-- A physical execution ending with a common clock and a false loop
guard at every agent. -/
def Completed (G : ℕ → SimpleGraph V) (U : ℕ) (first final : V → LocalState) : Prop :=
  PhysicalTrace G U first final ∧
    (∀ v, (final v).r + 1 = (final v).m) ∧
    (∀ v w, (final v).clock = (final w).clock)

def frequencyBound (U n N : ℕ) : ℕ :=
  5 * U * n * Nat.clog 2 (N + 1) + 11 * U * n * (n - 1) * Nat.clog 2 (n + 2)

variable [DecidableEq V] [Nonempty V]

/-- With a known positive number of leaders, all functions of the
multiset share the physical multiset protocol's two-term round bound. -/
theorem multiset_aggregates (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (hU : Fintype.card V ≤ U) (input : V → ℕ) (leader : V → Bool)
    (k : ℕ) (hk : 0 < k) (hleaders : Multileader.leaderCount leader = (k : ℚ))
    (N : ℕ) (hn : 2 ≤ Fintype.card V) (hN2 : 2 ≤ N)
    (hpos : ∀ v, 1 ≤ input v) (hN : ∀ v, input v ≤ N) :
    ∃ final : V → LocalState,
      Completed G U (initialized G hG U hU (MultisetExecution.encoded input leader)) final ∧
      (∀ v, ((final v).clock : ℝ) ≤
        198 * ((U : ℝ) * Fintype.card V * Real.log N +
          (U : ℝ) * (Fintype.card V : ℝ) ^ 2 * Real.log (Fintype.card V))) ∧
      (∀ (f : Multiset ℕ → β) v, f (localMultiset k (final v)) = f (inputMultiset input)) := by
  obtain ⟨final, trace, done, sync, cost, _, counts, support⟩ :=
    physical_multiset_correct_and_bounded G hG U hU input leader k hk hleaders N hn hN2 hpos hN
  exact ⟨final, ⟨trace, done, sync⟩, cost, fun f v =>
    congrArg f (localMultiset_eq k (final v) input (support v) (counts v))⟩

/-- No leader is needed for functions of the normalized input multiset. -/
theorem frequency_aggregates (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (hU : Fintype.card V ≤ U) (input : V → ℕ) (N : ℕ)
    (hpos : ∀ v, 1 ≤ input v) (hN : ∀ v, input v ≤ N) :
    ∃ final : V → LocalState,
      Completed G U (initialized G hG U hU input) final ∧
      (∀ v, (final v).clock ≤ frequencyBound U (Fintype.card V) N) ∧
      (∀ (f : Finset ℕ → (ℕ → ℚ) → β) v,
        f (localSupport (final v)) (localOutput (final v)) =
          f (InputFrequencyExecution.inputSet input) (inputFrequency input)) := by
  obtain ⟨final, trace, done, sync, cost, support, values⟩ :=
    physical_frequency_correct_and_bounded G hG U hU input N hpos hN
  refine ⟨final, ⟨trace, done, sync⟩, cost, ?_⟩
  intro f v
  have hv : localOutput (final v) = inputFrequency input := funext (values v)
  rw [support v, hv]

/-- Exact terminating average consensus, without a leader or a local
population-size parameter. The denominator appears only in the specification. -/
theorem average_consensus (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (hU : Fintype.card V ≤ U) (input : V → ℕ) (N : ℕ)
    (hpos : ∀ v, 1 ≤ input v) (hN : ∀ v, input v ≤ N) :
    ∃ final : V → LocalState,
      Completed G U (initialized G hG U hU input) final ∧
      (∀ v, (final v).clock ≤ frequencyBound U (Fintype.card V) N) ∧
      (∀ v, mean (localSupport (final v)) (localOutput (final v)) =
        (∑ u, (input u : ℚ)) / (Fintype.card V : ℚ)) := by
  obtain ⟨final, completed, cost, h⟩ :=
    frequency_aggregates (β := ℚ) G hG U hU input N hpos hN
  exact ⟨final, completed, cost, fun v => (h mean v).trans (mean_eq_average input)⟩

end OneBit.Aggregates
