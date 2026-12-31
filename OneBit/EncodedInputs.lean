import OneBit.DistinctExecution
import OneBit.UpperBounds

/-!
# Input Set with a common binary encoding

An alphabet symbol has a common injective code in `Fin (2 ^ b)`, including
the all-zero word. Adding one makes every input to DistinctValues positive.
Each agent decodes only its own returned set. Both conversions are local, so
the cost is the first-return time of the same physical Flood execution.
-/
namespace OneBit.EncodedInputs

variable {α V : Type*} {b : ℕ}

/-- Shift the code range from zero-based words to the integers 1 through 2^b. -/
def encode (code : α ↪ Fin (2 ^ b)) : α ↪ ℕ where
  toFun a := (code a).val + 1
  inj' := fun _ _ h => code.injective (Fin.ext (Nat.succ.inj h))

/-- Local decoding uses only the common codebook and the returned integers. -/
noncomputable def decode (code : α ↪ Fin (2 ^ b)) (s : Finset ℕ) : Finset α :=
  s.preimage (encode code) (encode code).injective.injOn

/-- Given an enumeration of the alphabet, decoding is a finite table scan. -/
theorem decode_by_table [Fintype α] (code : α ↪ Fin (2 ^ b)) (s : Finset ℕ) :
    decode code s = Finset.univ.filter (fun a => encode code a ∈ s) := by
  ext a
  simp [decode]

variable [Fintype V] [DecidableEq α]

theorem decode_inputs (code : α ↪ Fin (2 ^ b)) (x : V → α) :
    decode code (DistinctExecution.inputs (encode code ∘ x)) = Finset.univ.image x := by
  ext a
  simp only [decode, Finset.mem_preimage, DistinctExecution.inputs, Finset.mem_image,
    Function.comp_apply, (encode code).injective.eq_iff]

theorem encoded_card (code : α ↪ Fin (2 ^ b)) (x : V → α) :
    (DistinctExecution.inputs (encode code ∘ x)).card = (Finset.univ.image x).card := by
  rw [DistinctExecution.inputs, ← Finset.image_image]
  exact Finset.card_image_of_injective _ (encode code).injective

variable [DecidableEq V]

/-- All agents recover the original symbols. With q distinct symbols the
round bound is 5 U q (b + 1), including discovery and the last failed guard.
The extra bit covers the shifted code 2^b, even for b = 0. -/
theorem input_set (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (hU : Fintype.card V ≤ U) (start : ℕ) (code : α ↪ Fin (2 ^ b))
    (x : V → α) :
    let result := DistinctExecution.call G U start (encode code ∘ x)
    (∀ v, decode code (result.output v) = Finset.univ.image x) ∧
      result.rounds ≤ 5 * U * (Finset.univ.image x).card * (b + 1) := by
  dsimp only
  constructor
  · intro v
    rw [DistinctExecution.call_outputs G hG U hU, decode_inputs]
  · have hbits : Nat.clog 2 (2 ^ b + 1) ≤ b + 1 := by
      apply Nat.clog_le_of_le_pow
      rw [pow_succ]
      have hpos : 0 < (2 : ℕ) ^ b := by positivity
      omega
    have hcost := DistinctExecution.call_round_bound G hG U hU start
      (encode code ∘ x) (2 ^ b) (fun _ => Nat.succ_pos _) (fun v => (code (x v)).isLt)
    rw [encoded_card] at hcost
    exact hcost.trans (Nat.mul_le_mul_left _ hbits)

omit [DecidableEq α] in
/-- The paper's O(U n log N) bound when the shared code has at most
C times the ceiling binary logarithm of N bits. -/
theorem input_set_log_bound (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (hU : Fintype.card V ≤ U) (start : ℕ) (code : α ↪ Fin (2 ^ b))
    (x : V → α) (N C : ℕ) (hN : 2 ≤ N) (hb : b ≤ C * Nat.clog 2 N) :
    (DistinctExecution.call G U start (encode code ∘ x)).rounds ≤
      5 * U * Fintype.card V * ((C + 1) * Nat.clog 2 N) := by
  classical
  have hcard : (Finset.univ.image x).card ≤ Fintype.card V :=
    Finset.card_image_le.trans_eq Finset.card_univ
  have hbits : b + 1 ≤ (C + 1) * Nat.clog 2 N := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add hb (Nat.clog_pos (by decide) hN)
  exact (input_set G hG U hU start code x).2.trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ hcard) hbits)

omit [DecidableEq α] in
/-- The same round guarantee in the real-logarithm convention of the paper. -/
theorem input_set_real_bound (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (hU : Fintype.card V ≤ U) (start : ℕ) (code : α ↪ Fin (2 ^ b))
    (x : V → α) (N C : ℕ) (hN : 2 ≤ N) (hb : b ≤ C * Nat.clog 2 N) :
    ((DistinctExecution.call G U start (encode code ∘ x)).rounds : ℝ) ≤
      30 * ((C : ℝ) + 1) * U * Fintype.card V * Real.log N := by
  have hl : (Nat.clog 2 N : ℝ) ≤ 6 * Real.log N := by
    apply le_trans _ (UpperBounds.ceilLog_le_six_log N hN)
    exact_mod_cast Nat.clog_mono_right 2 (Nat.le_succ N)
  calc
    _ ≤ 5 * (U : ℝ) * Fintype.card V * (((C : ℝ) + 1) * Nat.clog 2 N) := by
      exact_mod_cast input_set_log_bound G hG U hU start code x N C hN hb
    _ ≤ 5 * (U : ℝ) * Fintype.card V * (((C : ℝ) + 1) * (6 * Real.log N)) := by
      gcongr
    _ = _ := by ring

end OneBit.EncodedInputs
