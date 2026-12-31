import Mathlib

/-!
# Finite ingredients of the input-set and local-space lower bounds

These results certify combinatorial components of the manuscript. They do not
claim a formalization of its asymptotic sparse-history estimate or its full
execution model. `SparseCode` explicitly records the input, active-round set,
and active observations, as used by the manuscript's encoding argument.
-/

namespace OneBit.LowerBound

open scoped BigOperators

/-- The exact finite code space for histories with at most `R` active rounds. -/
abbrev SparseCode (T D R : ℕ) :=
  Σ r : Fin (R + 1),
    ↥((Finset.univ : Finset (Fin T)).powersetCard r.val) × (Fin r.val → Fin D)

/-- A nonleader has `N` possible input values. -/
abbrev InputSparseCode (N T D R : ℕ) := Fin N × SparseCode T D R

/-- Exact cardinality underlying the sparse-history upper bound. -/
theorem sparseCode_card (T D R : ℕ) :
    Fintype.card (SparseCode T D R) =
      ∑ r ∈ Finset.range (R + 1), Nat.choose T r * D ^ r := by
  simp only [SparseCode, Fintype.card_sigma, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ]
  exact Fin.sum_univ_eq_sum_range (fun r => Nat.choose T r * D ^ r) (R + 1)

/-- The additional multiplicative factor for the initial input. -/
theorem inputSparseCode_card (N T D R : ℕ) :
    Fintype.card (InputSparseCode N T D R) =
      N * ∑ r ∈ Finset.range (R + 1), Nat.choose T r * D ^ r := by
  unfold InputSparseCode
  rw [Fintype.card_prod, Fintype.card_fin, sparseCode_card]

/-- Any injective encoding by sparse codes yields the paper's finite bound. -/
theorem histories_card_le {H : Type*} [Fintype H] (N T D R : ℕ)
    (encode : H → InputSparseCode N T D R) (hinj : Function.Injective encode) :
    Fintype.card H ≤
      N * ∑ r ∈ Finset.range (R + 1), Nat.choose T r * D ^ r := by
  rw [← inputSparseCode_card]
  exact Fintype.card_le_of_injective encode hinj

/-- Inactive observations are determined by the earlier history. Thus equal
active-round observations force equality of the complete histories. -/
theorem forced_history_ext (T : ℕ) {Observation : Type*}
    (predict : (t : Fin T) → (Fin t.val → Observation) → Observation)
    (active : Finset (Fin T)) (h₁ h₂ : Fin T → Observation)
    (hactive : ∀ t ∈ active, h₁ t = h₂ t)
    (hinactive₁ : ∀ t ∉ active, h₁ t =
      predict t (fun k => h₁ ⟨k.val, lt_trans k.isLt t.isLt⟩))
    (hinactive₂ : ∀ t ∉ active, h₂ t =
      predict t (fun k => h₂ ⟨k.val, lt_trans k.isLt t.isLt⟩)) : h₁ = h₂ := by
  classical
  have aux : ∀ n, ∀ t : Fin T, t.val = n → h₁ t = h₂ t := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro t ht
      by_cases ha : t ∈ active
      · exact hactive t ha
      · rw [hinactive₁ t ha, hinactive₂ t ha]
        congr 1
        funext k
        exact ih k.val (by omega) ⟨k.val, lt_trans k.isLt t.isLt⟩ rfl
  funext t
  exact aux t.val t rfl

/-- Deterministic replay makes an encoding injective when replay recovers a history. -/
theorem encoding_injective_of_replay {H Code : Type*}
    (encode : H → Code) (replay : Code → H)
    (hreplay : ∀ h, replay (encode h) = h) : Function.Injective encode := by
  intro h₁ h₂ heq
  calc
    h₁ = replay (encode h₁) := (hreplay h₁).symm
    _ = replay (encode h₂) := congrArg replay heq
    _ = h₂ := hreplay h₂

/-- Double-counting active agent-round pairs turns a per-round bound into
an aggregate activity budget. -/
theorem aggregate_activity_bound {V Round : Type*} [Fintype V] [Fintype Round]
    (active : V → Round → ℕ) (C : ℕ)
    (hround : ∀ t, ∑ v, active v t ≤ C) :
    ∑ v, ∑ t, active v t ≤ C * Fintype.card Round := by
  rw [Finset.sum_comm]
  calc
    ∑ t, ∑ v, active v t ≤ ∑ _t : Round, C :=
      Finset.sum_le_sum (fun t _ => hround t)
    _ = C * Fintype.card Round := by simp [Nat.mul_comm]

/-- The threshold hypothesis is the inequality guaranteed by the ceiling in the paper. -/
theorem at_least_half_quiet {V : Type*} [Fintype V]
    (activity : V → ℕ) (budget R : ℕ)
    (htotal : ∑ v, activity v ≤ budget)
    (hthreshold : 2 * budget ≤ Fintype.card V * R) :
    Fintype.card V ≤ 2 * (Finset.univ.filter (fun v => activity v ≤ R)).card := by
  classical
  let quiet := Finset.univ.filter (fun v => activity v ≤ R)
  let loud := Finset.univ.filter (fun v => ¬activity v ≤ R)
  have hparts : quiet.card + loud.card = Fintype.card V := by
    simpa [quiet, loud] using
      (Finset.univ.card_filter_add_card_filter_not (fun v => activity v ≤ R))
  have hlower : loud.card * (R + 1) ≤ ∑ v ∈ loud, activity v := by
    calc
      loud.card * (R + 1) = ∑ _v ∈ loud, (R + 1) := by simp
      _ ≤ ∑ v ∈ loud, activity v := by
        apply Finset.sum_le_sum
        intro v hv
        have hv' : ¬activity v ≤ R := (Finset.mem_filter.mp hv).2
        omega
  have hsub : (∑ v ∈ loud, activity v) ≤ ∑ v, activity v := by
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hloud : loud.card ≤ quiet.card := by
    by_contra h
    have hmul : quiet.card * R ≤ loud.card * R :=
      Nat.mul_le_mul_right R (by omega)
    nlinarith
  change Fintype.card V ≤ 2 * quiet.card
  omega

/-- Integer ceiling division gives the averaging threshold with no rounding gap. -/
theorem ceiling_threshold (m budget : ℕ) (hm : 0 < m) :
    2 * budget ≤ m * ((2 * budget + m - 1) / m) := by
  simpa [Nat.ceilDiv_eq_add_pred_div] using
    ((ceilDiv_le_iff_le_mul hm).mp (le_refl ((2 * budget) ⌈/⌉ m)))

/-- Applied separately to each input set, the averaging bound also bounds
the total number of quiet pairs. -/
theorem at_least_half_pairs_quiet {S V : Type*} [Fintype S] [Fintype V]
    (activity : S → V → ℕ) (budget R : ℕ)
    (htotal : ∀ s, ∑ v, activity s v ≤ budget)
    (hthreshold : 2 * budget ≤ Fintype.card V * R) :
    Fintype.card S * Fintype.card V ≤
      2 * ∑ s, (Finset.univ.filter (fun v => activity s v ≤ R)).card := by
  classical
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset S))
    (fun s _ => at_least_half_quiet (activity s) budget R (htotal s) hthreshold)
  simpa [Finset.mul_sum] using h

/-- An explicit finite analogue of the manuscript's indistinguishability step.
The only size assumption here is the displayed, computable sparse-code inequality. -/
theorem sparse_collision_across_input_sets {Q S : Type*} [Fintype Q]
    (N T D R : ℕ) (code : Q → InputSparseCode N T D R) (inputSet : Q → S)
    (hunique : ∀ q r, inputSet q = inputSet r → code q = code r → q = r)
    (hcard : N * ∑ r ∈ Finset.range (R + 1), Nat.choose T r * D ^ r <
      Fintype.card Q) :
    ∃ q r, inputSet q ≠ inputSet r ∧ code q = code r := by
  classical
  by_contra! h
  have hinj : Function.Injective code := by
    intro q r heq
    by_cases hs : inputSet q = inputSet r
    · exact hunique q r hs heq
    · exact False.elim (h q r hs heq)
  have hle := Fintype.card_le_of_injective code hinj
  rw [inputSparseCode_card] at hle
  omega

/-- More quiet pairs than histories forces a collision in different input sets,
provided that a history is unique among agents of any fixed input set. -/
theorem collision_across_input_sets {Q H S : Type*} [Fintype Q] [Fintype H]
    (history : Q → H) (inputSet : Q → S)
    (hunique : ∀ q r, inputSet q = inputSet r → history q = history r → q = r)
    (hcard : Fintype.card H < Fintype.card Q) :
    ∃ q r, inputSet q ≠ inputSet r ∧ history q = history r := by
  classical
  have hcollision : ∃ q r, q ≠ r ∧ history q = history r := by
    by_contra h
    have hinj : Function.Injective history := by
      intro q r heq
      by_contra hne
      exact h ⟨q, r, hne, heq⟩
    exact (Nat.not_le_of_gt hcard) (Fintype.card_le_of_injective history hinj)
  obtain ⟨q, r, hne, heq⟩ := hcollision
  exact ⟨q, r, fun hs => hne (hunique q r hs heq), heq⟩

/-- Equal local histories cannot produce two different correct outputs. -/
theorem collision_forces_error {H O : Type*} (output : H → O)
    {h₁ h₂ : H} {correct₁ correct₂ : O}
    (hh : h₁ = h₂) (hne : correct₁ ≠ correct₂) :
    output h₁ ≠ correct₁ ∨ output h₂ ≠ correct₂ := by
  by_contra! h
  exact hne (h.1.symm.trans ((congrArg output hh).trans h.2))

/-- A fixed leader value outside both nonleader sets cannot hide their difference. -/
theorem insert_leader_injective {α : Type*} [DecidableEq α] (leader : α)
    {s t : Finset α} (hs : leader ∉ s) (ht : leader ∉ t)
    (h : insert leader s = insert leader t) : s = t := by
  have := congrArg (fun u : Finset α => u.erase leader) h
  simpa [Finset.erase_insert, hs, ht] using this

/-- The paper's original construction uses one more value than its pool:
this identity formally identifies the universe-size error. -/
theorem outside_leader_increases_universe {α : Type*} [DecidableEq α]
    (pool : Finset α) (leader : α) (houtside : leader ∉ pool) :
    (insert leader pool).card = pool.card + 1 := by
  exact Finset.card_insert_of_notMem houtside

/-- Reserving one universe value does not weaken the ratio in the binomial
lower bound: `(N-1)/(n-1)` is at least `N/n`. -/
theorem reserved_universe_ratio (N n : ℕ) (hn : 2 ≤ n) (hN : n ≤ N) :
    (N : ℝ) / n ≤ ((N : ℝ) - 1) / ((n : ℝ) - 1) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hN' : (n : ℝ) ≤ N := by exact_mod_cast hN
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

/-- The standard binomial lower bound used in the appendix, without an
unspecified constant factor. -/
theorem choose_lower_ratio (n k : ℕ) (hkn : k ≤ n) :
    ((n : ℝ) / k) ^ k ≤ (Nat.choose n k : ℝ) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      by_cases hk : k = 0
      · subst k
        simp
      have hkpos : (0 : ℝ) < k := by exact_mod_cast (Nat.pos_of_ne_zero hk)
      have hden : (0 : ℝ) < k + 1 := by positivity
      have hnk : (k : ℝ) ≤ n := by exact_mod_cast (Nat.le_of_succ_le_succ hkn)
      have hratio : ((n : ℝ) + 1) / (k + 1) ≤ (n : ℝ) / k := by
        apply (div_le_div_iff₀ hden hkpos).mpr
        nlinarith
      have hpow : (((n : ℝ) + 1) / (k + 1)) ^ k ≤ (Nat.choose n k : ℝ) :=
        (pow_le_pow_left₀ (by positivity) hratio k).trans
          (ih n (Nat.le_of_succ_le_succ hkn))
      have hchoose : ((n : ℝ) + 1) * (Nat.choose n k : ℝ) =
          (Nat.choose (n + 1) (k + 1) : ℝ) * (k + 1) := by
        exact_mod_cast (Nat.add_one_mul_choose_eq n k)
      simp only [Nat.cast_add, Nat.cast_one, pow_succ]
      calc
        (((n : ℝ) + 1) / (k + 1)) ^ k * (((n : ℝ) + 1) / (k + 1)) ≤
            (Nat.choose n k : ℝ) * (((n : ℝ) + 1) / (k + 1)) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = (Nat.choose (n + 1) (k + 1) : ℝ) := by
          calc
            (Nat.choose n k : ℝ) * (((n : ℝ) + 1) / (k + 1)) =
                ((Nat.choose n k : ℝ) * ((n : ℝ) + 1)) / (k + 1) := by ring
            _ = (Nat.choose (n + 1) (k + 1) : ℝ) := by
              apply (div_eq_iff (ne_of_gt hden)).mpr
              nlinarith

/-- The corrected binomial count still gives the manuscript's exponential
lower bound at the original ratio `N/n`. -/
theorem corrected_choose_lower_ratio (N n : ℕ) (hn : 2 ≤ n) (hN : n ≤ N) :
    ((N : ℝ) / n) ^ (n - 1) ≤ (Nat.choose (N - 1) (n - 1) : ℝ) := by
  have hr := reserved_universe_ratio N n hn hN
  have hcastN : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hcastn : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  calc
    ((N : ℝ) / n) ^ (n - 1) ≤
        (((N - 1 : ℕ) : ℝ) / (n - 1 : ℕ)) ^ (n - 1) := by
      rw [hcastN, hcastn]
      exact pow_le_pow_left₀ (by positivity) hr _
    _ ≤ (Nat.choose (N - 1) (n - 1) : ℝ) :=
      choose_lower_ratio (N - 1) (n - 1) (Nat.sub_le_sub_right hN 1)

/-- Reserving a leader inside an `N`-element universe leaves `N-1` values. -/
theorem remaining_universe_card {α : Type*} [Fintype α] [DecidableEq α]
    (leader : α) :
    (Finset.univ.erase leader).card = Fintype.card α - 1 := by
  simp

/-- Corrected number of distinct nonleader input sets when the leader belongs
inside, rather than outside, the stipulated universe. -/
theorem leader_reserved_choices {α : Type*} [Fintype α] [DecidableEq α]
    (leader : α) (n : ℕ) :
    ((Finset.univ.erase leader).powersetCard (n - 1)).card =
      Nat.choose (Fintype.card α - 1) (n - 1) := by
  simp [Finset.card_powersetCard]

/-- For fixed positive network size, a frequency vector determines multiplicities. -/
theorem frequency_map_injective {α : Type*} (n : ℕ) (hn : 0 < n) :
    Function.Injective (fun counts : α → ℕ => fun x => (counts x : ℚ) / n) := by
  intro a b heq
  funext x
  have hvalue := congrFun heq x
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hab : (a x : ℚ) = b x := (div_left_inj' hnq).mp hvalue
  exact_mod_cast hab

/-- Distinct required outputs must use distinct local states. -/
theorem distinct_outputs_require_states {I State Output : Type*}
    [Fintype I] [Fintype State] (state : I → State) (out : State → Output)
    (required : I → Output) (hcorrect : ∀ i, out (state i) = required i)
    (hdistinct : Function.Injective required) :
    Fintype.card I ≤ Fintype.card State := by
  apply Fintype.card_le_of_injective state
  intro i j hij
  apply hdistinct
  calc
    required i = out (state i) := (hcorrect i).symm
    _ = out (state j) := congrArg out hij
    _ = required j := hcorrect j

/-- Frequency outputs remain injective when one agent's own input is fixed. -/
theorem fixed_input_frequency_injective {α : Type*} [DecidableEq α]
    (n : ℕ) (hn : 0 < n) (a : α) :
    Function.Injective (fun m : Sym α (n - 1) => fun x =>
      (((m : Multiset α).count x + if x = a then 1 else 0 : ℕ) : ℚ) / n) := by
  intro m₁ m₂ heq
  have hcounts := frequency_map_injective n hn heq
  apply Sym.ext
  apply Multiset.ext.mpr
  intro x
  exact Nat.add_right_cancel (congrFun hcounts x)

/-- Exact stars-and-bars cardinality for the other agents' input multisets. -/
theorem other_input_multisets_card (N n : ℕ) (hn : 1 ≤ n) :
    Fintype.card (Sym (Fin N) (n - 1)) = Nat.choose (n + N - 2) (n - 1) := by
  rw [Sym.card_sym_eq_choose, Fintype.card_fin]
  congr 1
  omega

/-- The exact finite state lower bound underlying the frequency-space remark.
`state m` is a correct eventual state reached for multiset `m` of the other inputs. -/
theorem frequency_space_state_bound {State : Type*} [Fintype State]
    (N n : ℕ) (hn : 0 < n) (a : Fin N)
    (state : Sym (Fin N) (n - 1) → State)
    (out : State → Fin N → ℚ)
    (hcorrect : ∀ m x, out (state m) x =
      (((m : Multiset (Fin N)).count x + if x = a then 1 else 0 : ℕ) : ℚ) / n) :
    Nat.choose (n + N - 2) (n - 1) ≤ Fintype.card State := by
  have hbound := distinct_outputs_require_states state out _
    (fun m => funext (hcorrect m)) (fixed_input_frequency_injective n hn a)
  rw [other_input_multisets_card N n hn] at hbound
  exact hbound

/-- Encoding every local state by at most `bits` bits gives the exact output
count inequality used before taking logarithms in the space lower bound. -/
theorem frequency_space_bit_bound {State : Type*} [Fintype State]
    (N n bits : ℕ) (hn : 0 < n) (a : Fin N)
    (state : Sym (Fin N) (n - 1) → State)
    (out : State → Fin N → ℚ)
    (hcorrect : ∀ m x, out (state m) x =
      (((m : Multiset (Fin N)).count x + if x = a then 1 else 0 : ℕ) : ℚ) / n)
    (hbits : Fintype.card State ≤ 2 ^ bits) :
    Nat.choose (n + N - 2) (n - 1) ≤ 2 ^ bits :=
  (frequency_space_state_bound N n hn a state out hcorrect).trans hbits

/-- For one agent, varying its own input gives `N` different frequency maps.
This is the separate singleton-population argument in the space remark. -/
theorem one_agent_frequency_space_bit_bound {State : Type*} [Fintype State]
    (N bits : ℕ) (state : Fin N → State) (out : State → Fin N → ℚ)
    (hcorrect : ∀ a x, out (state a) x = if x = a then 1 else 0)
    (hbits : Fintype.card State ≤ 2 ^ bits) : N ≤ 2 ^ bits := by
  have hinj : Function.Injective (fun a : Fin N => fun x =>
      if x = a then (1 : ℚ) else 0) := by
    intro a b heq
    by_contra hab
    have hval := congrFun heq a
    simp [hab] at hval
  have hbound := distinct_outputs_require_states state out _
    (fun a => funext (hcorrect a)) hinj
  simpa only [Fintype.card_fin] using hbound.trans hbits

end OneBit.LowerBound
