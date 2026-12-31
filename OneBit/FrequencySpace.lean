import OneBit.StateMachine

/-!
# Local space for Input Frequency on a static complete graph

The state type is unrestricted. A space budget only has to encode states
actually reachable at one specified agent. Even the decoder may depend on
the round. We use a common round after stabilization over the finite family
of all input assignments, so the clock conveys no information in the count.

The main theorem is `frequency_space_lower_bound`. It includes singleton networks.
-/

namespace OneBit.FrequencySpace

open OneBit.LowerBound

universe u

/-- Anonymous synchronous one-bit machine. Its fixed functions may incorporate
the common parameters n and N. The output register gives rational frequencies
indexed by natural input values. -/
structure Machine where
  State : Type u
  init : ℕ → Bool → State
  send : ℕ → State → Bool
  next : ℕ → State → ℕ → ℕ → State
  output : ℕ → State → ℕ → ℚ

variable {V : Type*} [Fintype V] {N : ℕ}

/-- Execution on the static complete graph. The symbol i in Fin N denotes
the literal positive input i+1. Both neighbor counts use the same vector of
broadcasts computed before the synchronous update. -/
noncomputable def run (A : Machine.{u}) (leader : V → Bool) (x : V → Fin N) :
    ℕ → V → A.State
  | 0, v => A.init ((x v).val + 1) (leader v)
  | t + 1, v =>
    let old := run A leader x t
    let b := fun w => A.send t (old w)
    A.next t (old v)
      (StateMachine.zeroObservation (SimpleGraph.completeGraph V) b v)
      (Adversary.observation (SimpleGraph.completeGraph V) b v)

/-- Eventual correctness at every agent, only on the complete graph. The
stabilization time may vary with the entire assignment. -/
def Stabilizes (A : Machine.{u}) (leader : V → Bool) (N : ℕ) : Prop :=
  ∀ x : V → Fin N, ∃ T : ℕ, ∀ t ≥ T, ∀ (v : V) (a : Fin N),
    A.output t (run A leader x t v) (a.val + 1) =
      ((Finset.univ.filter (fun w => x w = a)).card : ℚ) / Fintype.card V

/-- A fixed-width representation of the local state at v, including its
output. Only reachable states at the same time have to share an encoding. -/
def FitsAt (A : Machine.{u}) (leader : V → Bool) (N bits : ℕ) (v : V) : Prop :=
  ∀ t : ℕ, ∃ (encode : A.State → Fin (2 ^ bits)) (decode : Fin (2 ^ bits) → A.State),
    ∀ x : V → Fin N, decode (encode (run A leader x t v)) = run A leader x t v

/-- At one common time, decoding the bits at v suffices to report the
frequency map of every assignment, even if the output depends on the clock. -/
theorem common_time_codes (A : Machine.{u}) (leader : V → Bool) (v : V)
    (bits : ℕ) (hstable : Stabilizes A leader N) (hspace : FitsAt A leader N bits v) :
    ∃ (code : (V → Fin N) → Fin (2 ^ bits)) (out : Fin (2 ^ bits) → Fin N → ℚ),
      ∀ x a, out (code x) a =
        ((Finset.univ.filter (fun w => x w = a)).card : ℚ) / Fintype.card V := by
  classical
  unfold Stabilizes at hstable
  choose T hT using hstable
  let t := Finset.univ.sup T
  obtain ⟨encode, decode, hdecode⟩ := hspace t
  refine ⟨fun x => encode (run A leader x t v),
    fun i a => A.output t (decode i) (a.val + 1), ?_⟩
  intro x a
  dsimp only
  rw [hdecode]
  exact hT x t (Finset.le_sup (f := T) (Finset.mem_univ x)) v a

/-- Realize every multiset of the other agents' values while fixing the
agent v and its input a. A permutation puts v at the first position. -/
theorem realize_others (v : V) {k : ℕ} (hV : Fintype.card V = k + 1)
    (a : Fin N) (m : Sym (Fin N) k) :
    ∃ x : V → Fin N, x v = a ∧ ∀ b : Fin N,
      (Finset.univ.filter (fun w => x w = b)).card =
        (m : Multiset (Fin N)).count b + if b = a then 1 else 0 := by
  classical
  let e₀ : V ≃ Fin (k + 1) := Fintype.equivOfCardEq (by simpa using hV)
  let e := e₀.trans (Equiv.swap (e₀ v) 0)
  let values : List.Vector (Fin N) k := ⟨(m : Multiset (Fin N)).toList, by simp⟩
  let y : Fin (k + 1) → Fin N := Fin.cons a values.get
  refine ⟨y ∘ e, by simp [e, y], ?_⟩
  intro b
  have he : (Finset.univ.filter (fun w => (y ∘ e) w = b)).card =
      (Finset.univ.filter (fun i => y i = b)).card :=
    Finset.card_equiv e (by simp)
  have hc : values.toList.count b = (m : Multiset (Fin N)).count b := by
    change (m : Multiset (Fin N)).toList.count b = _
    rw [← Multiset.coe_count, Multiset.coe_toList]
  rw [he, Fin.card_filter_univ_succ]
  simp only [y, Fin.cons_zero, Fin.cons_succ, Fin.card_filter_univ_eq_vector_get_eq_count, hc]
  by_cases hab : b = a
  · simp [hab]
  · simp [hab, Ne.symm hab]

/-- On a singleton every possible value yields a different output.
Otherwise the inputs of the other agents already force the stars-and-bars
count, even with the chosen agent's own input fixed. -/
theorem execution_space_bit_bound (A : Machine.{u}) (leader : V → Bool)
    (v : V) (bits : ℕ) (hN : 2 ≤ N)
    (hstable : Stabilizes A leader N) (hspace : FitsAt A leader N bits v) :
    (if Fintype.card V = 1 then N
      else Nat.choose (Fintype.card V + N - 2) (Fintype.card V - 1)) ≤ 2 ^ bits := by
  obtain ⟨code, out, hcode⟩ := common_time_codes A leader v bits hstable hspace
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  split_ifs with h
  · refine one_agent_frequency_space_bit_bound N bits
      (fun a => code (fun _ => a)) out ?_ (by simp)
    intro a b
    rw [hcode]
    by_cases hab : b = a
    · simp [hab, h]
    · simp [hab, Ne.symm hab]
  · let a : Fin N := ⟨0, by omega⟩
    have hcard : Fintype.card V = Fintype.card V - 1 + 1 := by omega
    choose x hx using realize_others v hcard a
    refine frequency_space_bit_bound N (Fintype.card V) bits hn a
      (fun m => code (x m)) out ?_ (by simp)
    intro m b
    rw [hcode, (hx m).2 b]

/-- Uniform conversion of the exact state count to bits. For n at least
two, (n+N−2)/(n−1) is at least 1+N/n and n−1 is at least n/2. For one
agent we use N² ≥ N+1. -/
theorem log_bound_of_count (n N bits : ℕ) (hn : 0 < n) (hN : 2 ≤ N) (hsize : n ≤ N)
    (hcount : (if n = 1 then N else Nat.choose (n + N - 2) (n - 1)) ≤ 2 ^ bits) :
    (n : ℝ) / 2 * Real.logb 2 (1 + (N : ℝ) / n) ≤ (bits : ℝ) := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hpow : (1 + (N : ℝ) / n) ^ n ≤ ((2 : ℝ) ^ bits) ^ 2 := by
    by_cases h : n = 1
    · subst n
      rw [if_pos rfl] at hcount
      have hbits : (N : ℝ) ≤ 2 ^ bits := by exact_mod_cast hcount
      rw [Nat.cast_one, div_one, pow_one]
      exact (show 1 + (N : ℝ) ≤ (N : ℝ) ^ 2 by nlinarith).trans
        (pow_le_pow_left₀ (by positivity) hbits 2)
    · rw [if_neg h] at hcount
      have hn₂ : 2 ≤ n := by omega
      have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn₂
      have hratio : 1 + (N : ℝ) / n ≤
          ((n + N - 2 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 2 ≤ n + N), Nat.cast_sub hn,
          Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
        apply (add_le_add_right (reserved_universe_ratio N n hn₂ hsize) 1).trans
        apply le_of_eq
        have hne : (n : ℝ) - 1 ≠ 0 := by linarith
        field_simp
        ring
      have hhalf : (1 + (N : ℝ) / n) ^ (n - 1) ≤ (2 : ℝ) ^ bits := by
        calc
          _ ≤ _ := pow_le_pow_left₀ (by positivity) hratio (n - 1)
          _ ≤ _ := choose_lower_ratio (n + N - 2) (n - 1) (by omega)
          _ ≤ _ := by exact_mod_cast hcount
      calc
        _ ≤ (1 + (N : ℝ) / n) ^ ((n - 1) * 2) :=
          pow_le_pow_right₀ (by simp; positivity) (by omega)
        _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hhalf 2
  have hlog := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
    (by positivity : 0 < (1 + (N : ℝ) / n) ^ n)
    (by positivity : 0 < ((2 : ℝ) ^ bits) ^ 2)).mpr hpow
  rw [Real.logb_pow, Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), Nat.cast_ofNat] at hlog
  linarith

/-- Remark 3.3. Every agent of any nonempty finite population needs at
least (n/2) log₂(1+N/n) bits in the worst case, even if the machine only
has to stabilize on the static complete graph. Any fixed leader flags are
allowed, including the leaderless case. -/
theorem frequency_space_lower_bound (A : Machine.{u}) (leader : V → Bool)
    (v : V) (bits : ℕ) (hN : 2 ≤ N) (hsize : Fintype.card V ≤ N)
    (hstable : Stabilizes A leader N) (hspace : FitsAt A leader N bits v) :
    (Fintype.card V : ℝ) / 2 * Real.logb 2 (1 + (N : ℝ) / Fintype.card V) ≤ (bits : ℝ) :=
  log_bound_of_count (Fintype.card V) N bits (Fintype.card_pos_iff.mpr ⟨v⟩) hN hsize
    (execution_space_bit_bound A leader v bits hN hstable hspace)

/-- The polynomial-universe consequence following Remark 3.3, with explicit
constant ε/2. The inequality on N also covers rounding the universe size up. -/
theorem polynomial_universe_space_lower_bound (A : Machine.{u}) (leader : V → Bool)
    (v : V) (bits : ℕ) (hN : 2 ≤ N) (ε : ℝ) (hε : 0 < ε)
    (hpoly : (Fintype.card V : ℝ) ^ (1 + ε) ≤ (N : ℝ))
    (hstable : Stabilizes A leader N) (hspace : FitsAt A leader N bits v) :
    ε / 2 * Fintype.card V * Real.logb 2 (Fintype.card V) ≤ (bits : ℝ) := by
  let n : ℝ := Fintype.card V
  have hn : 1 ≤ n := by
    unfold n
    exact_mod_cast (show 1 ≤ Fintype.card V from Fintype.card_pos_iff.mpr ⟨v⟩)
  have hnpos : 0 < n := by linarith
  have hsize : Fintype.card V ≤ N := by
    have h := (Real.rpow_le_rpow_of_exponent_le hn
      (show (1 : ℝ) ≤ 1 + ε by linarith)).trans hpoly
    rw [Real.rpow_one] at h
    unfold n at h
    exact_mod_cast h
  have hr : n ^ ε ≤ 1 + (N : ℝ) / n := by
    have h : n ^ ε ≤ (N : ℝ) / n := by
      apply (le_div_iff₀ hnpos).mpr
      rw [mul_comm]
      change n ^ (1 + ε) ≤ (N : ℝ) at hpoly
      simpa only [Real.rpow_add hnpos, Real.rpow_one] using hpoly
    linarith
  have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (Real.rpow_pos_of_pos hnpos ε) hr
  rw [Real.logb_rpow_eq_mul_logb_of_pos hnpos] at hl
  calc
    _ = n / 2 * (ε * Real.logb 2 n) := by unfold n; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ n / 2)
    _ ≤ _ := frequency_space_lower_bound A leader v bits hN hsize hstable hspace

end OneBit.FrequencySpace
