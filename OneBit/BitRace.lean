import Mathlib

/-! Literal most-significant-bit candidate race, with original-input testBit. -/
namespace OneBit.BitRace

/-- One high-bit candidate set. -/
def high (b : ℕ) (C : Finset ℕ) : Finset ℕ := C.filter (fun x => x.testBit b = true)

/-- The literal candidate race: scan original input bits, retaining candidates
when some current candidate has a one, and reconstructing the winning value. -/
def scan : ℕ → Finset ℕ → ℕ × Finset ℕ
  | 0, C => (0, C)
  | b + 1, C =>
      let H := high b C
      if H.Nonempty then
        let r := scan b H
        (2 ^ b + r.1, r.2)
      else scan b C

theorem mod_split (x b : ℕ) :
    x % 2 ^ (b + 1) = x % 2 ^ b + (if x.testBit b then 2 ^ b else 0) := by
  rw [pow_succ, Nat.mod_mul, ← Nat.toNat_testBit]
  cases x.testBit b <;> simp

/-- At any intermediate depth, the scan maximizes precisely the unscanned
suffix and retains all candidates attaining that suffix. No input bound or
maximum is supplied to the algorithm. -/
theorem scan_suffix_spec (b : ℕ) (C : Finset ℕ) (hne : C.Nonempty) :
    (scan b C).2.Nonempty ∧
    (scan b C).2 = C.filter (fun x => x % 2 ^ b = (scan b C).1) ∧
    (∀ x ∈ C, x % 2 ^ b ≤ (scan b C).1) ∧ (scan b C).1 < 2 ^ b := by
  induction b generalizing C with
  | zero => simp [scan, Nat.mod_one, hne]
  | succ b ih =>
      let H := high b C
      by_cases hh : H.Nonempty
      · obtain ⟨hwin, heq, hmax, hlt⟩ := ih H hh
        have hs : scan (b + 1) C = (2 ^ b + (scan b H).1, (scan b H).2) := by
          simp [scan, H, hh]
        rw [hs]
        dsimp only
        refine ⟨hwin, ?_, ?_, ?_⟩
        · rw [heq]
          ext x
          simp only [Finset.mem_filter]
          have hxH : x ∈ H ↔ x ∈ C ∧ x.testBit b = true := by simp [H, high]
          simp only [hxH]
          rw [mod_split]
          by_cases hb : x.testBit b = true
          · simp [hb, Nat.add_comm]
          · have hbf : x.testBit b = false := Bool.eq_false_of_not_eq_true hb
            have hmod : x % 2 ^ b < 2 ^ b := Nat.mod_lt _ (by positivity)
            simp only [hbf, Bool.false_eq_true, and_false, if_false, Nat.add_zero,
              false_and, false_iff, not_and]
            intro _
            omega
        · intro x hx
          rw [mod_split]
          by_cases hb : x.testBit b = true
          · have hxH : x ∈ H := Finset.mem_filter.mpr ⟨hx, hb⟩
            have hm := hmax x hxH
            simp only [hb, ↓reduceIte]
            omega
          · have hbf : x.testBit b = false := Bool.eq_false_of_not_eq_true hb
            have hmod : x % 2 ^ b < 2 ^ b := Nat.mod_lt _ (by positivity)
            simp only [hbf, Bool.false_eq_true, if_false, Nat.add_zero]
            omega
        · rw [pow_succ]
          omega
      · have hbits : ∀ x ∈ C, x.testBit b = false := by
          intro x hx
          apply Bool.eq_false_of_not_eq_true
          intro hb
          exact hh ⟨x, Finset.mem_filter.mpr ⟨hx, hb⟩⟩
        obtain ⟨hwin, heq, hmax, hlt⟩ := ih C hne
        have hs : scan (b + 1) C = scan b C := by simp [scan, H, hh]
        rw [hs]
        refine ⟨hwin, ?_, ?_, ?_⟩
        · rw [heq]
          ext x
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hx, he⟩
            exact ⟨hx, by simpa [mod_split, hbits x hx] using he⟩
          · rintro ⟨hx, he⟩
            exact ⟨hx, by simpa [mod_split, hbits x hx] using he⟩
        · intro x hx
          simpa [mod_split, hbits x hx] using hmax x hx
        · rw [pow_succ]
          omega

/-- With sufficiently many discovered bits, the race returns an actual maximum
and retains exactly the agents holding that value. -/
theorem scan_spec (b : ℕ) (C : Finset ℕ) (hne : C.Nonempty)
    (hbound : ∀ x ∈ C, x < 2 ^ b) :
    (scan b C).1 ∈ C ∧ (∀ x ∈ C, x ≤ (scan b C).1) ∧
      (scan b C).2 = {(scan b C).1} := by
  obtain ⟨hwin, heq, hmax, _⟩ := scan_suffix_spec b C hne
  have heq' : (scan b C).2 = C.filter (fun x => x = (scan b C).1) := by
    rw [heq]
    apply Finset.filter_congr
    intro x hx
    rw [Nat.mod_eq_of_lt (hbound x hx)]
  obtain ⟨x, hx⟩ := hwin
  have hx' := Finset.mem_filter.mp (heq' ▸ hx)
  have hm : (scan b C).1 ∈ C := hx'.2 ▸ hx'.1
  refine ⟨hm, ?_, ?_⟩
  · intro x hx
    simpa only [Nat.mod_eq_of_lt (hbound x hx)] using hmax x hx
  · rw [heq']
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨And.right, fun h => ⟨h ▸ hm, h⟩⟩

end OneBit.BitRace
