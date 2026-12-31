import Mathlib

/-!
The arithmetic reduction in Section 5.2, conditional on correct frequencies.
This does not assume that the distributed frequency algorithm is verified.
-/
namespace OneBit.Multileader

def encode (x : ℕ) (b : Bool) : ℕ := 2 * x + if b then 1 else 0

theorem encode_injective : Function.Injective (fun p : ℕ × Bool => encode p.1 p.2) := by
  intro ⟨x, b⟩ ⟨y, c⟩ h
  cases b <;> cases c <;> simp_all [encode] <;> omega

theorem encode_decode (x : ℕ) (b : Bool) : encode x b / 2 = x := by
  cases b <;> simp [encode]
  omega

theorem encode_odd_iff (x : ℕ) (b : Bool) : encode x b % 2 = 1 ↔ b = true := by
  cases b <;> simp [encode]

theorem encode_bound (x N : ℕ) (b : Bool) (hx : x ≤ N) :
    encode x b ≤ 2 * N + 1 := by
  cases b <;> simp [encode] <;> omega

theorem encode_positive (x : ℕ) (b : Bool) (hx : 0 < x) : 0 < encode x b := by
  cases b <;> simp [encode]
  omega

variable {V : Type*} [Fintype V]

/-- Multiplicity as a rational integer, so the frequency arithmetic stays exact. -/
noncomputable def multiplicity (x : V → ℕ) (a : ℕ) : ℚ :=
  ∑ v, if x v = a then 1 else 0

noncomputable def leaderCount (b : V → Bool) : ℚ :=
  ∑ v, if b v = true then 1 else 0

/-- The arithmetic counts are the actual finite fiber cardinalities. -/
theorem multiplicity_eq_card (x : V → ℕ) (a : ℕ) :
    multiplicity x a = ((Finset.univ.filter (fun v => x v = a)).card : ℚ) := by
  classical
  simp [multiplicity]

/-- With synthetic input one, its multiplicity is exactly population size,
as used by the Counting corollary. -/
theorem synthetic_counting :
    multiplicity (fun _ : V => 1) 1 = (Fintype.card V : ℚ) := by
  simp [multiplicity]

theorem encoded_multiplicity_split (x : V → ℕ) (b : V → Bool) (a : ℕ) :
    multiplicity (fun v => encode (x v) (b v)) (2 * a) +
      multiplicity (fun v => encode (x v) (b v)) (2 * a + 1) =
        multiplicity x a := by
  classical
  unfold multiplicity
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  cases hb : b v <;> simp only [encode, hb, Bool.false_eq_true, ↓reduceIte]
  all_goals split_ifs <;> norm_num at * <;> omega

/-- Summing any predicate of values over the frequency support is the same as
summing the predicate over the actual agents and dividing by population size. -/
theorem aggregate_multiplicity (x : V → ℕ) (Z : Finset ℕ)
    (hZ : ∀ v, x v ∈ Z) (P : ℕ → Prop) [DecidablePred P] :
    ∑ z ∈ Z, (if P z then multiplicity x z else 0) =
      ∑ v, if P (x v) then (1 : ℚ) else 0 := by
  classical
  unfold multiplicity
  have hi : ∀ z, (if P z then ∑ v, if x v = z then (1 : ℚ) else 0 else 0) =
      ∑ v, if P z then (if x v = z then (1 : ℚ) else 0) else 0 := by
    intro z
    by_cases hp : P z <;> simp [hp]
  simp_rw [hi]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  have hid : ∀ z, (if P z then if x v = z then (1 : ℚ) else 0 else 0) =
      if x v = z then (if P (x v) then 1 else 0) else 0 := by
    intro z
    by_cases hz : x v = z
    · subst z; simp
    · simp [hz]
  simp_rw [hid]
  simp [hZ v]

theorem odd_aggregate (x : V → ℕ) (b : V → Bool) (Z : Finset ℕ)
    (hZ : ∀ v, encode (x v) (b v) ∈ Z) :
    ∑ z ∈ Z, (if z % 2 = 1 then
      multiplicity (fun v => encode (x v) (b v)) z else 0) = leaderCount b := by
  classical
  rw [aggregate_multiplicity _ _ hZ]
  simp only [encode_odd_iff, leaderCount]

theorem recover_population (n k : ℚ) (hn : n ≠ 0) (hk : k ≠ 0) :
    k / (k / n) = n := by
  field_simp

theorem recover_multiplicity (n c₀ c₁ : ℚ) (hn : n ≠ 0) :
    n * (c₀ / n + c₁ / n) = c₀ + c₁ := by
  field_simp

/-- The complete returned-multiplicity equation, assuming the input-frequency
oracle is correct at every encoded value and `k` is the actual leader count. -/
theorem multileader_reduction (x : V → ℕ) (b : V → Bool)
    (Z : Finset ℕ) (hZ : ∀ v, encode (x v) (b v) ∈ Z)
    (n k : ℚ) (hn : n ≠ 0) (hk : k ≠ 0) (hleaders : leaderCount b = k)
    (f : ℕ → ℚ)
    (hf : ∀ z, f z = multiplicity (fun v => encode (x v) (b v)) z / n) :
    let fL := ∑ z ∈ Z, if z % 2 = 1 then f z else 0
    k / fL = n ∧ ∀ a, (k / fL) * (f (2 * a) + f (2 * a + 1)) = multiplicity x a := by
  classical
  dsimp only
  have hL : (∑ z ∈ Z, if z % 2 = 1 then f z else 0) = k / n := by
    simp_rw [hf]
    have hi : ∀ z, (if z % 2 = 1 then
        multiplicity (fun v => encode (x v) (b v)) z / n else 0) =
        (if z % 2 = 1 then multiplicity (fun v => encode (x v) (b v)) z else 0) / n := by
      intro z; split_ifs <;> simp
    simp_rw [hi]
    rw [← Finset.sum_div, odd_aggregate x b Z hZ, hleaders]
  rw [hL, recover_population n k hn hk]
  refine ⟨rfl, ?_⟩
  intro a
  rw [hf, hf, recover_multiplicity n _ _ hn, encoded_multiplicity_split]

/-- The reduction instantiated with the actual number of agents and a known
positive natural leader count. Correct encoded frequencies give the actual
population size and actual natural multiplicities (viewed in the rationals). -/
theorem multileader_correct_population_and_counts [Nonempty V]
    (x : V → ℕ) (b : V → Bool) (Z : Finset ℕ)
    (hZ : ∀ v, encode (x v) (b v) ∈ Z)
    (k : ℕ) (hk : 0 < k) (hleaders : leaderCount b = (k : ℚ))
    (f : ℕ → ℚ)
    (hf : ∀ z, f z = multiplicity (fun v => encode (x v) (b v)) z /
      (Fintype.card V : ℚ)) :
    let fL := ∑ z ∈ Z, if z % 2 = 1 then f z else 0
    (k : ℚ) / fL = (Fintype.card V : ℚ) ∧
      ∀ a, ((k : ℚ) / fL) * (f (2 * a) + f (2 * a + 1)) =
        ((Finset.univ.filter (fun v => x v = a)).card : ℚ) := by
  have hn : (Fintype.card V : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := V)
  have hkq : (k : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  simpa only [multiplicity_eq_card] using
    multileader_reduction x b Z hZ (Fintype.card V) k hn hkq hleaders f hf

end OneBit.Multileader
