import Mathlib

/-!
# The two-block ring adversary

Agents occupy positions `Fin n` on a cycle; the first `z` positions send zero
and the remaining positions send one. The lemmas certify that at most four
positions have an oppositely coloured neighbour. They also certify the forced
observations of every other position. These are combinatorial statements about
the adversary's chosen cyclic order, independent of an algorithm's state space.
-/

namespace OneBit.Ring

/-- Successor position in a cycle. -/
def next (n i : ℕ) : ℕ := (i + 1) % n

/-- Predecessor position in a cycle. -/
def prev (n i : ℕ) : ℕ := (i + n - 1) % n

/-- The initial block sends zero and the final block sends one. -/
def blockBit (z i : ℕ) : Bool := decide (z ≤ i)

/-- At least one adjacent position sends a different bit. -/
def Active (n z i : ℕ) : Prop :=
  blockBit z (next n i) ≠ blockBit z i ∨
  blockBit z (prev n i) ≠ blockBit z i

instance (n z i : ℕ) : Decidable (Active n z i) := by
  unfold Active
  infer_instance

/-- The count of one-bits received from the two adjacent positions. -/
def ones (n z i : ℕ) : ℕ :=
  (blockBit z (next n i)).toNat + (blockBit z (prev n i)).toNat

/-- Away from the last cyclic position, the successor does not wrap. -/
theorem next_of_not_last {n i : ℕ} (hi : i < n) (hlast : i ≠ n - 1) :
    next n i = i + 1 := by
  unfold next
  apply Nat.mod_eq_of_lt
  omega

/-- Away from zero, the predecessor does not wrap. -/
theorem prev_of_ne_zero {n i : ℕ} (hi : i < n) (hzero : i ≠ 0) :
    prev n i = i - 1 := by
  unfold prev
  have h : i + n - 1 = (i - 1) + n := by omega
  rw [h, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

/-- Every active vertex is an endpoint of one of the two constant-bit blocks. -/
theorem active_mem_boundaries {n z i : ℕ} (hi : i < n)
    (ha : Active n z i) : i ∈ ({0, z - 1, z, n - 1} : Finset ℕ) := by
  classical
  by_contra h
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
  have hnxt : next n i = i + 1 := next_of_not_last hi h.2.2.2
  have hprv : prev n i = i - 1 := prev_of_ne_zero hi h.1
  have hnext : blockBit z (next n i) = blockBit z i := by
    rw [hnxt]
    have hequiv : (z ≤ i + 1) ↔ (z ≤ i) := by omega
    simp only [blockBit, hequiv]
  have hprev : blockBit z (prev n i) = blockBit z i := by
    rw [hprv]
    have hequiv : (z ≤ i - 1) ↔ (z ≤ i) := by omega
    simp only [blockBit, hequiv]
  exact ha.elim (fun hn => hn hnext) (fun hp => hp hprev)

/-- Finite set of active agents in the chosen cyclic order. -/
def activeVertices (n z : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => Active n z i.val)

/-- The central constant `C = 4` in the input-set lower-bound adversary. -/
theorem activeVertices_card_le_four (n z : ℕ) :
    (activeVertices n z).card ≤ 4 := by
  have hinj : Function.Injective (fun i : Fin n => i.val) := Fin.val_injective
  have hcard := Finset.card_image_of_injective (activeVertices n z) hinj
  have hsub : (activeVertices n z).image (fun i => i.val) ⊆
      ({0, z - 1, z, n - 1} : Finset ℕ) := by
    intro i hi
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
    exact active_mem_boundaries v.isLt (Finset.mem_filter.mp hv).2
  calc
    (activeVertices n z).card =
        ((activeVertices n z).image (fun i => i.val)).card := hcard.symm
    _ ≤ ({0, z - 1, z, n - 1} : Finset ℕ).card := Finset.card_le_card hsub
    _ ≤ 4 := Finset.card_le_four

/-- An inactive vertex receives two copies of its own outgoing bit. -/
theorem inactive_forced_ones {n z i : ℕ} (h : ¬Active n z i) :
    ones n z i = 2 * (blockBit z i).toNat := by
  have hnext : blockBit z (next n i) = blockBit z i :=
    not_ne_iff.mp (not_or.mp h).1
  have hprev : blockBit z (prev n i) = blockBit z i :=
    not_ne_iff.mp (not_or.mp h).2
  simp only [ones, hnext, hprev]
  omega

/-- The forced observation is exactly zero or two according to the outgoing bit. -/
theorem inactive_observation {n z i : ℕ} (h : ¬Active n z i) :
    ones n z i = if blockBit z i then 2 else 0 := by
  rw [inactive_forced_ones h]
  cases blockBit z i <;> rfl

/-- All observations, including active ones, belong to the three-value alphabet. -/
theorem observation_le_two (n z i : ℕ) : ones n z i ≤ 2 := by
  unfold ones
  cases blockBit z (next n i) <;> cases blockBit z (prev n i) <;> decide

/-- Successor and predecessor are distinct on an actual simple ring (`n ≥ 3`). -/
theorem neighbours_distinct {n i : ℕ} (hn : 3 ≤ n) (hi : i < n) :
    next n i ≠ prev n i := by
  by_cases hzero : i = 0
  · subst i
    simp only [next, prev, zero_add]
    rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : n - 1 < n)]
    omega
  · by_cases hlast : i = n - 1
    · subst i
      have hn' : n - 1 + 1 = n := by omega
      rw [next, hn', Nat.mod_self, prev_of_ne_zero (by omega) (by omega)]
      omega
    · rw [next_of_not_last hi hlast, prev_of_ne_zero hi hzero]
      omega

/-- The numeric successor is the successor in mathlib's simple cycle graph. -/
theorem next_eq_fin_add (n : ℕ) (i : Fin (n + 3)) :
    next (n + 3) i.val = (i + 1).val := by
  simp [next, Fin.val_add]

/-- The numeric predecessor is the predecessor in mathlib's simple cycle graph. -/
theorem prev_eq_fin_sub (n : ℕ) (i : Fin (n + 3)) :
    prev (n + 3) i.val = (i - 1).val := by
  simp only [prev, Fin.val_sub, Fin.val_one]
  congr 1
  omega

/-- The finite position definition of activity agrees with actual graph adjacency. -/
theorem cycleGraph_active_iff (n z : ℕ) (v : Fin (n + 3)) :
    (∃ u, (SimpleGraph.cycleGraph (n + 3)).Adj v u ∧
      blockBit z u.val ≠ blockBit z v.val) ↔ Active (n + 3) z v.val := by
  simp only [← SimpleGraph.mem_neighborSet, SimpleGraph.cycleGraph_neighborSet,
    Set.mem_insert_iff, Set.mem_singleton_iff, or_and_right, exists_or,
    exists_eq_left, Active, next_eq_fin_add, prev_eq_fin_sub]
  exact or_comm

/-- A graph-level version of the four-active-vertices bound. -/
theorem cycleGraph_active_card_le_four (n z : ℕ) :
    (Finset.univ.filter (fun v : Fin (n + 3) =>
      ∃ u, (SimpleGraph.cycleGraph (n + 3)).Adj v u ∧
        blockBit z u.val ≠ blockBit z v.val)).card ≤ 4 := by
  simp only [cycleGraph_active_iff]
  exact activeVertices_card_le_four (n + 3) z

/-- The adversary's indexed ring is connected and every vertex has degree two. -/
theorem cycleGraph_is_connected_degree_two (n : ℕ) :
    (SimpleGraph.cycleGraph (n + 3)).Connected ∧
      ∀ v, (SimpleGraph.cycleGraph (n + 3)).degree v = 2 := by
  exact ⟨SimpleGraph.cycleGraph_connected, fun _ => SimpleGraph.cycleGraph_degree_three_le⟩

end OneBit.Ring
