import OneBit.RationalEliminationBits

/-! Every intermediate state in the actual elimination fold is the reduction
of a prefix of the original rows. Prefix independence and the proved Cramer
bound therefore bound every materialized intermediate entry. -/
namespace OneBit.RationalElimination

def prefixRows {m r : ℕ} (rows : Fin r → Row m) (k : ℕ) (hk : k ≤ r) : Fin k → Row m :=
  fun i => rows (Fin.castLE hk i)

def prefixState {m r : ℕ} (rows : Fin r → Row m) (k : ℕ) : ElimState m :=
  reduce ((List.ofFn rows).take k)

@[simp] theorem prefixState_zero {m r : ℕ} (rows : Fin r → Row m) :
    prefixState rows 0 = initial m := rfl

theorem prefixState_successor {m r : ℕ} (rows : Fin r → Row m) (k : ℕ) (hk : k < r) :
    prefixState rows (k + 1) = step (prefixState rows k) (rows ⟨k, hk⟩) := by
  unfold prefixState reduce
  rw [List.take_succ_eq_append_getElem (by simpa using hk)]
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.getElem_ofFn]

theorem take_ofFn_eq_prefix {m r : ℕ} (rows : Fin r → Row m) (k : ℕ) (hk : k ≤ r) :
    (List.ofFn rows).take k = List.ofFn (prefixRows rows k hk) := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left hk]
  · intro i hi hj
    simp only [List.getElem_take, List.getElem_ofFn, prefixRows]
    rfl

theorem prefixState_eq_matrixState {m r : ℕ} (rows : Fin r → Row m)
    (k : ℕ) (hk : k ≤ r) : prefixState rows k = matrixState (prefixRows rows k hk) := by
  unfold prefixState matrixState
  rw [take_ofFn_eq_prefix rows k hk]

theorem prefix_independent {m r : ℕ} (rows : Fin r → Row m)
    (hindep : LinearIndependent ℚ rows) (k : ℕ) (hk : k ≤ r) :
    LinearIndependent ℚ (prefixRows rows k hk) :=
  hindep.comp (Fin.castLE hk) (Fin.castLE_injective hk)

/-- This is the actual state before processing the kth input row, with no
intermediate-state size premise supplied by the caller. -/
theorem prefix_entry_size {m r : ℕ} (rows : Fin r → Row m)
    (hindep : LinearIndependent ℚ rows) (B : ℕ)
    (hnum : ∀ k i, (rows k i).num.natAbs ≤ 2 ^ B)
    (hden : ∀ k i, (rows k i).den ≤ 2 ^ B)
    (k : ℕ) (hk : k ≤ r) (j i : Fin m) :
    EliminationSize.Height ((prefixState rows k).col j i) (storedBits m B) := by
  rw [prefixState_eq_matrixState rows k hk]
  exact stored_entry_size (prefixRows rows k hk) (prefix_independent rows hindep k hk) B
    (fun a b => hnum (Fin.castLE hk a) b) (fun a b => hden (Fin.castLE hk a) b) j i

end OneBit.RationalElimination
