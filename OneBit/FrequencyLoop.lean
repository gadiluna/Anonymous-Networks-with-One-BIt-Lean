import OneBit.FrequencyState

/-! A terminating loop with the actual InputFrequency invariant. Its
transition argument is instantiated by the concrete distributed constraint
round in InputFrequencyExecution. The fuel is the agents' known bound U;
the proved communication bound counts only iterations actually executed. -/
namespace OneBit.FrequencyLoop

open OneBit.FrequencyState

variable {V : Type*} [Fintype V] [Nonempty V] (input : V → ℕ)

structure Checked where
  config : Config V
  valid : Valid input config
  clock : ℕ

variable {input}

abbrev Advance := (s : Checked input) → s.config.r + 1 < s.config.m → Checked input

/-- Unroll the paper's guarded loop using the common known population bound.
Once the rank reaches m−1, no further transition or communication occurs. -/
def run (advance : Advance (input := input)) : ℕ → Checked input → Checked input
  | 0, s => s
  | fuel + 1, s =>
    if h : s.config.r + 1 < s.config.m then run advance fuel (advance s h) else s

omit [Nonempty V] in
theorem run_rank_mono (advance : Advance (input := input))
    (hgrow : ∀ s h, (advance s h).config.r = s.config.r + 1)
    (fuel : ℕ) (s : Checked input) :
    s.config.r ≤ (run advance fuel s).config.r := by
  induction fuel generalizing s with
  | zero => exact le_rfl
  | succ fuel ih =>
    simp only [run]
    split_ifs with h
    · have ht := ih (advance s h)
      rw [hgrow] at ht
      omega
    · exact le_rfl

/-- The loop has terminated after enough unrollings, proved from the
preserved linear-algebra invariant, not assumed as a final rank hypothesis. -/
theorem run_done (advance : Advance (input := input))
    (hgrow : ∀ s h, (advance s h).config.r = s.config.r + 1)
    (fuel : ℕ) (s : Checked input)
    (henough : Fintype.card V ≤ s.config.r + fuel + 1) :
    (run advance fuel s).config.r + 1 = (run advance fuel s).config.m := by
  induction fuel generalizing s with
  | zero =>
    have hr := constraint_count_lt input s.config s.valid
    have hm := classes_le_population input s.config s.valid
    simpa only [run] using (show s.config.r + 1 = s.config.m by omega)
  | succ fuel ih =>
    simp only [run]
    split_ifs with h
    · apply ih (advance s h)
      rw [hgrow]
      omega
    · have hr := constraint_count_lt input s.config s.valid
      omega

theorem run_known_bound_done (advance : Advance (input := input))
    (hgrow : ∀ s h, (advance s h).config.r = s.config.r + 1)
    (U : ℕ) (hU : Fintype.card V ≤ U) (s : Checked input) :
    (run advance U s).config.r + 1 = (run advance U s).config.m :=
  run_done advance hgrow U s (by omega)

omit [Nonempty V] in
/-- Charge communication to the actual number of independent equations
added; padding the fuel never adds communication after the guard is false. -/
theorem run_cost (advance : Advance (input := input))
    (hgrow : ∀ s h, (advance s h).config.r = s.config.r + 1)
    (K : ℕ) (hcost : ∀ s h, (advance s h).clock ≤ s.clock + K)
    (fuel : ℕ) (s : Checked input) :
    (run advance fuel s).clock ≤
      s.clock + ((run advance fuel s).config.r - s.config.r) * K := by
  induction fuel generalizing s with
  | zero => simp [run]
  | succ fuel ih =>
    simp only [run]
    split_ifs with h
    · have hc := ih (advance s h)
      have hr := run_rank_mono advance hgrow fuel (advance s h)
      have hs := hcost s h
      rw [hgrow] at hc hr
      have he : ((run advance fuel (advance s h)).config.r - s.config.r) =
          ((run advance fuel (advance s h)).config.r - (s.config.r + 1)) + 1 := by omega
      rw [he, Nat.add_mul]
      omega
    · simp

/-- The population bound on rank gives the claimed at-most n−1 iterations
and the corresponding total communication charge. -/
theorem run_population_cost (advance : Advance (input := input))
    (hgrow : ∀ s h, (advance s h).config.r = s.config.r + 1)
    (K : ℕ) (hcost : ∀ s h, (advance s h).clock ≤ s.clock + K)
    (fuel : ℕ) (s : Checked input) :
    (run advance fuel s).clock ≤ s.clock + (Fintype.card V - 1) * K := by
  have hc := run_cost advance hgrow K hcost fuel s
  have hr := constraint_count_lt input (run advance fuel s).config (run advance fuel s).valid
  have hm := classes_le_population input (run advance fuel s).config (run advance fuel s).valid
  have hd : (run advance fuel s).config.r - s.config.r ≤ Fintype.card V - 1 := by omega
  exact hc.trans (Nat.add_le_add_left (Nat.mul_le_mul_right K hd) _)

end OneBit.FrequencyLoop
