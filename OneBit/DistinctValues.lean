import Mathlib

/-!
The bit race and distinct-value extraction in Algorithm 2.
The OR calls are represented by exact nonemptiness tests. `Flood.lean` separately
establishes that distributed flooding implements those tests. This module does
not model local program counters or the scheduling of the calls.
-/
namespace OneBit.DistinctValues

/-- Scan from the most significant bit, retaining the high-bit candidates when
there are any. Subtraction removes the bit just scanned from their suffixes. -/
def race : ℕ → Finset ℕ → ℕ
  | 0, _ => 0
  | b + 1, S =>
    let H := S.filter (fun x => 2 ^ b ≤ x)
    if H.Nonempty then
      2 ^ b + race b (H.image (fun x => x - 2 ^ b))
    else race b S

/-- The bit race returns a present value and dominates every candidate. -/
theorem race_spec (b : ℕ) (S : Finset ℕ) (hne : S.Nonempty)
    (hbound : ∀ x ∈ S, x < 2 ^ b) :
    race b S ∈ S ∧ ∀ x ∈ S, x ≤ race b S := by
  induction b generalizing S with
  | zero =>
      obtain ⟨x, hx⟩ := hne
      have hzero : x = 0 := by have := hbound x hx; simp at this; omega
      subst x
      constructor
      · exact hx
      · intro y hy; have := hbound y hy; simpa [race] using Nat.le_of_lt_succ this
  | succ b ih =>
      let H := S.filter (fun x => 2 ^ b ≤ x)
      by_cases hh : H.Nonempty
      · have hn : (H.image (fun x => x - 2 ^ b)).Nonempty := hh.image _
        have hb : ∀ x ∈ H.image (fun x => x - 2 ^ b), x < 2 ^ b := by
          intro x hx
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
          have hyS := (Finset.mem_filter.mp hy).1
          have hyB := (Finset.mem_filter.mp hy).2
          have := hbound y hyS
          rw [pow_succ] at this
          omega
        obtain ⟨hm, hmax⟩ := ih _ hn hb
        obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hm
        have hyS := (Finset.mem_filter.mp hy).1
        have hyB := (Finset.mem_filter.mp hy).2
        have hr : race (b + 1) S = y := by
          simp only [race, show S.filter (fun x => 2 ^ b ≤ x) = H from rfl,
            if_pos hh]
          omega
        rw [hr]
        refine ⟨hyS, ?_⟩
        intro x hx
        by_cases hxB : 2 ^ b ≤ x
        · have hxH : x ∈ H := Finset.mem_filter.mpr ⟨hx, hxB⟩
          have := hmax _ (Finset.mem_image.mpr ⟨x, hxH, rfl⟩)
          omega
        · omega
      · have hb : ∀ x ∈ S, x < 2 ^ b := by
          intro x hx
          by_contra hn
          exact hh ⟨x, Finset.mem_filter.mpr ⟨hx, by omega⟩⟩
        simpa only [race, show S.filter (fun x => 2 ^ b ≤ x) = H from rfl,
          if_neg hh] using ih S hne hb

theorem race_eq_max (b : ℕ) (S : Finset ℕ) (hne : S.Nonempty)
    (hbound : ∀ x ∈ S, x < 2 ^ b) : race b S = S.max' hne := by
  obtain ⟨hm, hmax⟩ := race_spec b S hne hbound
  exact le_antisymm (S.le_max' _ hm) (S.max'_le _ _ hmax)

/-- The outer extraction loop, with a fuel parameter for total recursion. -/
def extract (b : ℕ) : ℕ → Finset ℕ → List ℕ
  | 0, _ => []
  | k + 1, S =>
    if S.Nonempty then
      let y := race b S
      y :: extract b k (S.erase y)
    else []

/-- Exactly `q` extraction iterations recover the entire set, with no repeats. -/
theorem extract_spec (b k : ℕ) (S : Finset ℕ) (hfuel : S.card ≤ k)
    (hbound : ∀ x ∈ S, x < 2 ^ b) :
    (extract b k S).toFinset = S ∧ (extract b k S).Nodup := by
  induction k generalizing S with
  | zero =>
      have he : S = ∅ := Finset.card_eq_zero.mp (by omega)
      subst S
      simp [extract]
  | succ k ih =>
      by_cases hne : S.Nonempty
      · have hm := (race_spec b S hne hbound).1
        have hc := Finset.card_erase_add_one hm
        obtain ⟨hs, hn⟩ := ih (S.erase (race b S)) (by omega)
          (fun x hx => hbound x (Finset.mem_of_mem_erase hx))
        simp only [extract, if_pos hne, List.toFinset_cons, List.nodup_cons]
        constructor
        · rw [hs]; exact Finset.insert_erase hm
        · refine ⟨?_, hn⟩
          intro hmem
          have hmem' : race b S ∈ (extract b k (S.erase (race b S))).toFinset :=
            List.mem_toFinset.mpr hmem
          rw [hs] at hmem'
          exact Finset.notMem_erase _ _ hmem'
      · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        simp [extract, he]

theorem extract_length (b k : ℕ) (S : Finset ℕ) (hfuel : S.card ≤ k)
    (hbound : ∀ x ∈ S, x < 2 ^ b) : (extract b k S).length = S.card := by
  obtain ⟨hs, hn⟩ := extract_spec b k S hfuel hbound
  exact (List.toFinset_card_of_nodup hn).symm.trans (congrArg Finset.card hs)

/-- The first phase stops at the least exponent with `2^b > maximum`. -/
theorem discovered_length (X : ℕ) :
    X < 2 ^ (Nat.clog 2 (X + 1)) ∧
      ∀ b < Nat.clog 2 (X + 1), 2 ^ b ≤ X := by
  constructor
  · have := Nat.le_pow_clog (by norm_num : 1 < (2 : ℕ)) (X + 1)
    omega
  · intro b hb
    have := (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < (2 : ℕ))).mp hb
    omega

theorem discovered_length_positive (X : ℕ) (hX : 1 ≤ X) :
    1 ≤ Nat.clog 2 (X + 1) := by
  have := (discovered_length X).1
  by_contra h
  have he : Nat.clog 2 (X + 1) = 0 := by omega
  simp [he] at this
  omega

/-- Instrument the exact OR-oracle extraction recursion. Each nonempty stage
uses a guard and `b` bit tests; the final empty stage uses one failed guard. -/
def extractWithCost (b : ℕ) : ℕ → Finset ℕ → List ℕ × ℕ
  | 0, _ => ([], 0)
  | k + 1, S =>
    if S.Nonempty then
      let y := race b S
      let rest := extractWithCost b k (S.erase y)
      (y :: rest.1, rest.2 + b + 1)
    else ([], 1)

theorem extraction_exact_cost (b k : ℕ) (S : Finset ℕ) (hfuel : S.card < k)
    (hbound : ∀ x ∈ S, x < 2 ^ b) :
    extractWithCost b k S = (extract b k S, S.card * (b + 1) + 1) := by
  induction k generalizing S with
  | zero => omega
  | succ k ih =>
      by_cases hne : S.Nonempty
      · have hm := (race_spec b S hne hbound).1
        have hc := Finset.card_erase_add_one hm
        have hrec := ih (S.erase (race b S)) (by omega)
          (fun x hx => hbound x (Finset.mem_of_mem_erase hx))
        simp only [extractWithCost, extract, if_pos hne, hrec]
        congr 1
        rw [← hc]
        ring
      · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        simp [extractWithCost, extract, he]

/-- A complete OR-oracle implementation, whose discovered length is the unique
value characterized above. The discovery phase uses `b + 1` tests. -/
def distinctWithCost (S : Finset ℕ) : List ℕ × ℕ :=
  let b := Nat.clog 2 (S.sup id + 1)
  let result := extractWithCost b (S.card + 1) S
  (result.1, result.2 + b + 1)

/-- Correctness and exact OR-call count of this oracle-level implementation. -/
theorem distinctWithCost_spec (S : Finset ℕ) :
    let b := Nat.clog 2 (S.sup id + 1)
    (distinctWithCost S).1.toFinset = S ∧
    (distinctWithCost S).1.Nodup ∧
    (distinctWithCost S).2 = (S.card + 1) * (b + 1) + 1 := by
  dsimp only
  have hb : ∀ x ∈ S, x < 2 ^ Nat.clog 2 (S.sup id + 1) := by
    intro x hx
    have hle : x ≤ S.sup id := Finset.le_sup (f := id) hx
    exact lt_of_le_of_lt hle (discovered_length (S.sup id)).1
  unfold distinctWithCost
  dsimp only
  rw [extraction_exact_cost _ _ _ (by omega) hb]
  obtain ⟨hs, hn⟩ := extract_spec _ (S.card + 1) S (by omega) hb
  refine ⟨hs, hn, ?_⟩
  dsimp only
  ring

/-- Exact call count: bit-length discovery, extraction guards (including the
final failed guard), and `b` bit tests for each of the `q` distinct values. -/
def floodCalls (b q : ℕ) : ℕ := (b + 1) + (q + 1) + q * b

theorem floodCalls_formula (b q : ℕ) :
    floodCalls b q = (q + 1) * (b + 1) + 1 := by
  unfold floodCalls; ring

theorem floodCalls_bound (b q : ℕ) (hb : 1 ≤ b) (hq : 1 ≤ q) :
    floodCalls b q ≤ 5 * q * b := by
  unfold floodCalls
  have hqb : q ≤ q * b := by nlinarith
  have hbq : b ≤ q * b := by nlinarith
  have hqb1 : 1 ≤ q * b := by nlinarith
  nlinarith

theorem round_bound (U b q : ℕ) (hb : 1 ≤ b) (hq : 1 ≤ q) :
    (U - 1) * floodCalls b q ≤ 5 * U * q * b := by
  have h := floodCalls_bound b q hb hq
  calc
    (U - 1) * floodCalls b q ≤ U * (5 * q * b) :=
      Nat.mul_le_mul (Nat.sub_le U 1) h
    _ = 5 * U * q * b := by ring

/-- Explicit finite version of the paper's `O(U q log M)` estimate. This uses
the instrumented oracle implementation and the integer ceiling logarithm,
without any asymptotic notation or hidden constants. -/
theorem distinct_round_bound (S : Finset ℕ) (U M : ℕ) (hne : S.Nonempty)
    (hpositive : ∀ x ∈ S, 1 ≤ x) (hbound : ∀ x ∈ S, x ≤ M) :
    (U - 1) * (distinctWithCost S).2 ≤
      5 * U * S.card * Nat.clog 2 (M + 1) := by
  let b := Nat.clog 2 (S.sup id + 1)
  have hmax : 1 ≤ S.sup id := by
    obtain ⟨x, hx⟩ := hne
    exact (hpositive x hx).trans (Finset.le_sup (f := id) hx)
  have hb : 1 ≤ b := discovered_length_positive _ hmax
  have hq : 1 ≤ S.card := Finset.card_pos.mpr hne
  have hsup : S.sup id ≤ M := Finset.sup_le hbound
  have hbM : b ≤ Nat.clog 2 (M + 1) :=
    Nat.clog_mono_right 2 (Nat.add_le_add_right hsup 1)
  have hcost : (distinctWithCost S).2 = floodCalls b S.card := by
    rw [(distinctWithCost_spec S).2.2, floodCalls_formula]
  rw [hcost]
  exact (round_bound U b S.card hb hq).trans (Nat.mul_le_mul_left _ hbM)

/-- Applied to actual agents, the returned values equal the original input
set. Equal inputs are represented once, as required by Input Set. -/
theorem input_set_correct {V : Type*} [Fintype V] (x : V → ℕ) :
    (distinctWithCost (Finset.univ.image x)).1.toFinset = Finset.univ.image x :=
  (distinctWithCost_spec _).1

end OneBit.DistinctValues
