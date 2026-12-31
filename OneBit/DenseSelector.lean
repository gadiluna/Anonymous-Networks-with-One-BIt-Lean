import OneBit.RationalEliminationBits
import OneBit.RationalEliminationRREF

/-!
# Arithmetic complexity of the ordered selector

A dense implementation can cache each new row's pairings with the kernel
columns. The restriction of those columns to free coordinates is an
identity matrix with zeros in the discarded columns. Only pivot positions
need arithmetic. We count rational operations, including comparisons, in
this schedule. Copying an entry, indexing and loop control are separate
from field arithmetic. The binary solver has its own cost proof.
-/

namespace OneBit.DenseSelector

open OneBit.RationalElimination

variable {m : ℕ}

/-- Only the coordinates outside the free set require a dot product. -/
def pairing (s : ElimState m) (a : Row m) (j : Fin m) : ℚ :=
  (if j ∈ s.free then a j else 0) + ∑ i ∈ s.freeᶜ, a i * s.col j i

theorem pairing_eq (s : ElimState m) (a : Row m) (j : Fin m)
    (hi : FreeIdentity s) (hz : ZeroInactive s) :
    pairing s a j = a ⬝ᵥ s.col j := by
  unfold pairing dotProduct
  rw [← s.free.sum_add_sum_compl]
  congr 1
  by_cases hj : j ∈ s.free
  · rw [if_pos hj, Finset.sum_eq_single_of_mem j hj]
    · simp [hi j hj j hj]
    · intro i hi' hne
      simp [hi i hi' j hj, hne]
  · simp [hj, hz j hj]

/-- At each pivot we keep the identity block intact, copying its entries.
The vector of pairings is evaluated once per input row. -/
def cachedStep (s : ElimState m) (a : Row m) : ElimState m :=
  let v := Vector.ofFn (pairing s a)
  let c := s.free.filter (fun j => v.get j ≠ 0)
  if h : c.Nonempty then
    let p := c.min' h
    let f := s.free.erase p
    materialize ⟨f, fun j i => if i ∈ f then s.col j i
      else s.col j i - v.get j / v.get p * s.col p i⟩
  else s

theorem cachedStep_eq (s : ElimState m) (a : Row m)
    (hi : FreeIdentity s) (hz : ZeroInactive s) : cachedStep s a = step s a := by
  have he : pairing s a = fun j => a ⬝ᵥ s.col j := funext (fun j => pairing_eq s a j hi hz)
  unfold cachedStep step candidates
  simp only [he, Vector.get_ofFn, materialize_eq]
  split_ifs with hp
  · unfold pivotStep
    congr 1
    funext j i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs with hf
    · obtain ⟨hne, him⟩ := Finset.mem_erase.mp hf
      have hpm := (Finset.mem_filter.mp (Finset.min'_mem _ hp)).1
      rw [hi i him _ hpm, if_neg hne, mul_zero, sub_zero]
    · rfl
  · rfl

/-- Per column we use at most two operations per old pivot in the dot
product, one final addition, one zero test and three operations per new
pivot position (division, multiplication, subtraction). -/
def charge (s t : ElimState m) : ℕ :=
  ∑ _j : Fin m, ((∑ _i ∈ s.freeᶜ, (2 : ℕ)) + 1 + 1 +
    ∑ _i ∈ t.freeᶜ, (3 : ℕ))

theorem charge_le (s : ElimState m) (a : Row m) :
    charge s (step s a) ≤ m * (2 * s.freeᶜ.card + 2 + 3 * (s.freeᶜ.card + 1)) := by
  have hcard : (step s a).freeᶜ.card ≤ s.freeᶜ.card + 1 := by
    simp only [Finset.card_compl, Fintype.card_fin]
    have h := step_card_bound s a
    omega
  simp only [charge, Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin]
  exact Nat.mul_le_mul_left m (by omega)

/-- The state and arithmetic charge of this row schedule. -/
def run : List (Row m) → ElimState m → ElimState m × ℕ
  | [], s => (s, 0)
  | a :: xs, s =>
    let t := cachedStep s a
    let tail := run xs t
    (tail.1, charge s t + tail.2)

theorem run_spec (xs : List (Row m)) (s : ElimState m)
    (hi : FreeIdentity s) (hz : ZeroInactive s) :
    (run xs s).1 = xs.foldl step s ∧
    (run xs s).2 ≤ 5 * m * xs.length * (s.freeᶜ.card + xs.length) := by
  induction xs generalizing s with
  | nil => simp [run]
  | cons a xs ih =>
    simp only [run, cachedStep_eq s a hi hz, List.foldl_cons, List.length_cons]
    obtain ⟨he,hc⟩ := ih (step s a) (step_identity s a hi) (step_zeroInactive s a hz)
    refine ⟨he, ?_⟩
    have hcard : (step s a).freeᶜ.card ≤ s.freeᶜ.card + 1 := by
      simp only [Finset.card_compl, Fintype.card_fin]
      have h := step_card_bound s a
      omega
    have hh := Nat.mul_le_mul_left (5 * m * xs.length)
      (Nat.add_le_add_right hcard xs.length)
    nlinarith [charge_le s a, Nat.zero_le (m * xs.length)]

def select {r : ℕ} (rows : Fin r → Row m) : Finset (Fin m) × ℕ :=
  let result := run (List.ofFn rows) (initial m)
  let q := if h : result.1.free.Nonempty then result.1.col (result.1.free.min' h) else 0
  (Finset.univ.filter (fun i => 0 < q i), result.2 + m)

/-- The ordered selector needs at most 5mr² + m arithmetic operations
including the final sign tests. This also covers an empty row list. -/
theorem select_spec {r : ℕ} (rows : Fin r → Row m) :
    (select rows).1 = chooseProgressSet rows ∧ (select rows).2 ≤ 5 * m * r^2 + m := by
  obtain ⟨he,hc⟩ := run_spec (List.ofFn rows) (initial m) (initial_identity m)
    (initial_zeroInactive m)
  constructor
  · unfold select
    simp only [he]
    rfl
  · change (run (List.ofFn rows) (initial m)).2 + m ≤ _
    have hi : (initial m).freeᶜ.card = 0 := by simp [initial]
    rw [hi, List.length_ofFn, zero_add] at hc
    exact Nat.add_le_add_right (by rw [pow_two, ← mul_assoc]; exact hc) _

/-- The arithmetic bound applies to the actual progress-set guarantee. -/
theorem select_progress {r : ℕ} (rows : Fin r → Row m)
    (hsize : r + 2 ≤ m) (c : Fin m → ℝ) (hc : ∀ i, 0 < c i)
    (hvalid : ∀ k, (fun i => (rows k i : ℝ)) ⬝ᵥ c = 0) :
    Algebra.IsProgressSet
      (Submodule.span ℝ (Set.range (fun k i => (rows k i : ℝ))))
      (↑(select rows).1 : Set (Fin m)) ∧ (select rows).2 ≤ 5 * m * r^2 + m := by
  rw [(select_spec rows).1]
  exact ⟨progress_correct rows hsize c hc hvalid, (select_spec rows).2⟩

end OneBit.DenseSelector
