import OneBit.RationalEliminationComplete

/-!
# The canonical reduced row echelon matrix of the executable elimination

The executable kernel-column algorithm preserves the original column order.
Its surviving coordinates are exactly the free coordinates of the reduced
row echelon system reconstructed below. This connects the executable selector
to the manuscript's least-free-coordinate RREF rule.
-/

namespace OneBit.RationalElimination

open scoped BigOperators

/-- Each surviving kernel column vanishes strictly below its named coordinate. -/
def UpperTriangular {m : ℕ} (s : ElimState m) : Prop :=
  ∀ j ∈ s.free, ∀ i, j < i → s.col j i = 0

theorem initial_upperTriangular (m : ℕ) : UpperTriangular (initial m) := by
  intro j hj i hji
  simp [initial, ne_of_gt hji]

theorem step_upperTriangular {m : ℕ} (s : ElimState m) (a : Row m)
    (hs : UpperTriangular s) : UpperTriangular (step s a) := by
  unfold step
  rw [materialize_eq]
  split_ifs with hp
  · intro j hj i hji
    have hjold := (Finset.mem_erase.mp hj).2
    have hpfree := (Finset.mem_filter.mp (Finset.min'_mem (candidates s a) hp)).1
    change s.col j i - ((a ⬝ᵥ s.col j) / (a ⬝ᵥ s.col _)) * s.col _ i = 0
    rw [hs j hjold i hji]
    by_cases hpi : (candidates s a).min' hp < i
    · rw [hs _ hpfree i hpi]
      simp
    · have hjp : j < (candidates s a).min' hp := lt_of_lt_of_le hji (le_of_not_gt hpi)
      have hjdot : a ⬝ᵥ s.col j = 0 := by
        by_contra hjnz
        have hjmem : j ∈ candidates s a := Finset.mem_filter.mpr ⟨hjold, hjnz⟩
        exact (not_le_of_gt hjp) (Finset.min'_le _ j hjmem)
      rw [hjdot]
      simp
  · exact hs

theorem fold_upperTriangular {m : ℕ} (rows : List (Row m)) (s : ElimState m)
    (hs : UpperTriangular s) : UpperTriangular (rows.foldl step s) := by
  induction rows generalizing s with
  | nil => exact hs
  | cons a rows ih => exact ih (step s a) (step_upperTriangular s a hs)

theorem matrixState_upperTriangular {m r : ℕ} (rows : Fin r → Row m) :
    UpperTriangular (matrixState rows) :=
  fold_upperTriangular _ _ (initial_upperTriangular m)

/-- The pivot positions, without changing any column index. -/
def pivotCoordinates {m r : ℕ} (rows : Fin r → Row m) : Finset (Fin m) :=
  (matrixState rows).freeᶜ

/-- The row with leading pivot at `p`; free-column entries are the negative
of the corresponding kernel-column entries. -/
def rrefRow {m r : ℕ} (rows : Fin r → Row m) (p : Fin m) : Row m :=
  Pi.single p 1 - ∑ j ∈ (matrixState rows).free, (matrixState rows).col j p • Pi.single j 1

theorem rrefRow_apply {m r : ℕ} (rows : Fin r → Row m) (p i : Fin m) :
    rrefRow rows p i = (if i = p then 1 else 0) -
      if i ∈ (matrixState rows).free then (matrixState rows).col i p else 0 := by
  simp [rrefRow, Finset.sum_apply, Pi.single_apply]

theorem rref_pivot_one {m r : ℕ} (rows : Fin r → Row m) (p : Fin m)
    (hp : p ∈ pivotCoordinates rows) : rrefRow rows p p = 1 := by
  have hpfree : p ∉ (matrixState rows).free := Finset.mem_compl.mp hp
  simp [rrefRow_apply, hpfree]

theorem rref_pivot_columns {m r : ℕ} (rows : Fin r → Row m) (p q : Fin m)
    (hq : q ∈ pivotCoordinates rows) :
    rrefRow rows p q = if q = p then 1 else 0 := by
  have hqfree : q ∉ (matrixState rows).free := Finset.mem_compl.mp hq
  simp [rrefRow_apply, hqfree]

theorem rref_before_pivot_zero {m r : ℕ} (rows : Fin r → Row m) (p i : Fin m)
    (hip : i < p) : rrefRow rows p i = 0 := by
  rw [rrefRow_apply]
  by_cases hi : i ∈ (matrixState rows).free
  · rw [if_neg (ne_of_lt hip), if_pos hi, matrixState_upperTriangular rows i hi p hip]
    simp
  · simp [ne_of_lt hip, hi]

theorem rrefRow_dot {m r : ℕ} (rows : Fin r → Row m) (p : Fin m) (x : Row m) :
    rrefRow rows p ⬝ᵥ x = x p - ∑ j ∈ (matrixState rows).free,
      (matrixState rows).col j p * x j := by
  simp only [rrefRow, sub_dotProduct, sum_dotProduct, smul_dotProduct,
    single_dotProduct, one_mul, smul_eq_mul]

theorem rref_same_kernel {m r : ℕ} (rows : Fin r → Row m) (x : Row m) :
    (∀ k, rows k ⬝ᵥ x = 0) ↔
      ∀ p ∈ pivotCoordinates rows, rrefRow rows p ⬝ᵥ x = 0 := by
  constructor
  · intro hx p hp
    have heq := congrFun (matrixState_reconstructs rows x hx) p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at heq
    rw [rrefRow_dot, heq]
    simp only [mul_comm]
    exact sub_self _
  · intro hx
    have heq : x = ∑ j ∈ (matrixState rows).free, x j • (matrixState rows).col j := by
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hi : i ∈ (matrixState rows).free
      · calc
          x i = ∑ j ∈ (matrixState rows).free, x j * (if i = j then 1 else 0 : ℚ) := by
            simp [hi]
          _ = _ := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [matrixState_identity rows i hi j hj]
      · have hh := hx i (Finset.mem_compl.mpr hi)
        rw [rrefRow_dot] at hh
        have hheq := sub_eq_zero.mp hh
        simpa only [mul_comm] using hheq
    intro k
    rw [heq, dotProduct_sum]
    apply Finset.sum_eq_zero
    intro j hj
    rw [dotProduct_smul, matrixState_annihilates rows k j hj, smul_zero]

/-- A reduced row echelon family is indexed by its unchanged pivot positions.
Ordering this finite pivot set orders its leading entries strictly increasingly. -/
def ReducedRows {m : ℕ} (P : Finset (Fin m)) (A : Fin m → Row m) : Prop :=
  (∀ p ∈ P, ∀ q ∈ P, A p q = if q = p then 1 else 0) ∧
  (∀ p ∈ P, ∀ i, i < p → A p i = 0)

def pivotRowSpan {m : ℕ} (P : Finset (Fin m)) (A : Fin m → Row m) : Submodule ℚ (Row m) :=
  Submodule.span ℚ (A '' (↑P : Set (Fin m)))

theorem rref_reduced {m r : ℕ} (rows : Fin r → Row m) :
    ReducedRows (pivotCoordinates rows) (rrefRow rows) := by
  constructor
  · exact fun p hp q hq => rref_pivot_columns rows p q hq
  · exact fun p hp i hip => rref_before_pivot_zero rows p i hip

theorem rational_dot_nondegenerate (m : ℕ) :
    (dotProductBilin ℚ ℚ : Row m →ₗ[ℚ] Row m →ₗ[ℚ] ℚ).Nondegenerate := by
  constructor
  · intro x hx
    funext i
    have hh : x ⬝ᵥ Pi.single i 1 = 0 := hx (Pi.single i 1)
    simpa using hh
  · intro x hx
    funext i
    have hh : Pi.single i 1 ⬝ᵥ x = 0 := hx (Pi.single i 1)
    simpa using hh

theorem span_orthogonal_iff {m : ℕ} {ι : Type*} (A : ι → Row m) (x : Row m) :
    x ∈ LinearMap.BilinForm.orthogonal (dotProductBilin ℚ ℚ : LinearMap.BilinForm ℚ (Row m)) (Submodule.span ℚ (Set.range A)) ↔
      ∀ i, A i ⬝ᵥ x = 0 := by
  constructor
  · intro hx i
    exact hx _ (Submodule.subset_span (Set.mem_range_self i))
  · intro hx
    let f : Row m →ₗ[ℚ] ℚ := (dotProductBilin ℚ ℚ).flip x
    have hle : Submodule.span ℚ (Set.range A) ≤ f.ker := by
      apply Submodule.span_le.mpr
      rintro a ⟨i, rfl⟩
      exact hx i
    exact fun a ha => hle ha

theorem pivotSpan_orthogonal_iff {m : ℕ} (P : Finset (Fin m)) (A : Fin m → Row m)
    (x : Row m) :
    x ∈ LinearMap.BilinForm.orthogonal (dotProductBilin ℚ ℚ : LinearMap.BilinForm ℚ (Row m)) (pivotRowSpan P A) ↔
      ∀ p ∈ P, A p ⬝ᵥ x = 0 := by
  constructor
  · intro hx p hp
    exact hx _ (Submodule.subset_span ⟨p, hp, rfl⟩)
  · intro hx
    let f : Row m →ₗ[ℚ] ℚ := (dotProductBilin ℚ ℚ).flip x
    have hle : pivotRowSpan P A ≤ f.ker := by
      apply Submodule.span_le.mpr
      rintro a ⟨p, hp, rfl⟩
      exact hx p hp
    exact fun a ha => hle ha

/-- The reconstructed RREF has exactly the original row space. -/
theorem rref_same_rowSpan {m r : ℕ} (rows : Fin r → Row m) :
    pivotRowSpan (pivotCoordinates rows) (rrefRow rows) =
      Submodule.span ℚ (Set.range rows) := by
  let B : LinearMap.BilinForm ℚ (Row m) := dotProductBilin ℚ ℚ
  have href : B.IsRefl := by
    intro x y h
    change y ⬝ᵥ x = 0
    rw [dotProduct_comm]
    exact h
  have horth : B.orthogonal (pivotRowSpan (pivotCoordinates rows) (rrefRow rows)) =
      B.orthogonal (Submodule.span ℚ (Set.range rows)) := by
    ext x
    rw [pivotSpan_orthogonal_iff, span_orthogonal_iff]
    exact (rref_same_kernel rows x).symm
  have hh := congrArg B.orthogonal horth
  simpa only [B.orthogonal_orthogonal (rational_dot_nondegenerate m) href] using hh

/-- Coordinates at pivots uniquely reconstruct every member of a reduced
row family's span. -/
theorem reducedRows_reconstructs {m : ℕ} (P : Finset (Fin m)) (A : Fin m → Row m)
    (hA : ReducedRows P A) (x : Row m) (hx : x ∈ pivotRowSpan P A) :
    x = ∑ p ∈ P, x p • A p := by
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨p, hp, rfl⟩ := ha
    change p ∈ P at hp
    calc
      A p = ∑ q ∈ P, (if q = p then 1 else 0 : ℚ) • A q := by simp [hp]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro q hq
        rw [hA.1 p hp q hq]
  | zero => simp
  | add x y hx hy ihx ihy =>
    simpa only [Pi.add_apply, add_smul, Finset.sum_add_distrib] using congrArg₂ (· + ·) ihx ihy
  | smul c x hx ih =>
    simpa only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum] using congrArg (c • ·) ih

theorem reducedRows_pivots_subset {m : ℕ} (P Q : Finset (Fin m))
    (A B : Fin m → Row m) (hA : ReducedRows P A) (hB : ReducedRows Q B)
    (hspan : pivotRowSpan P A ≤ pivotRowSpan Q B) : P ⊆ Q := by
  intro p hp
  by_contra hpQ
  have hmem : A p ∈ pivotRowSpan Q B := hspan (Submodule.subset_span ⟨p, hp, rfl⟩)
  have heq := congrFun (reducedRows_reconstructs Q B hB (A p) hmem) p
  have hpone : A p p = 1 := by simpa using hA.1 p hp p hp
  have hzero : (∑ q ∈ Q, A p q • B q) p = 0 := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_eq_zero
    intro q hq
    by_cases hqp : q < p
    · rw [hA.2 p hp q hqp, zero_mul]
    · have hne : q ≠ p := ne_of_mem_of_not_mem hq hpQ
      have hpq : p < q := by omega
      rw [hB.2 q hq p hpq, mul_zero]
  rw [hpone, hzero] at heq
  exact one_ne_zero heq

/-- A reduced row echelon system is unique, including its free-coordinate
set, among all reduced systems with the same row space. -/
theorem reducedRows_unique {m : ℕ} (P Q : Finset (Fin m))
    (A B : Fin m → Row m) (hA : ReducedRows P A) (hB : ReducedRows Q B)
    (hspan : pivotRowSpan P A = pivotRowSpan Q B) :
    P = Q ∧ ∀ p ∈ P, A p = B p := by
  have hpq : P = Q := Finset.Subset.antisymm
    (reducedRows_pivots_subset P Q A B hA hB hspan.le)
    (reducedRows_pivots_subset Q P B A hB hA hspan.ge)
  refine ⟨hpq, ?_⟩
  subst Q
  intro p hp
  have hmem : A p ∈ pivotRowSpan P B := hspan.le (Submodule.subset_span ⟨p, hp, rfl⟩)
  rw [reducedRows_reconstructs P B hB (A p) hmem]
  calc
    _ = ∑ q ∈ P, (if q = p then 1 else 0 : ℚ) • B q := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [hA.1 p hp q hq]
    _ = B p := by simp [hp]

/-- The manuscript's RREF witness: least free coordinate is one, all other
free coordinates are zero, and pivot coordinates are read from the RREF. -/
def rrefWitness {m : ℕ} (P : Finset (Fin m)) (A : Fin m → Row m) : Row m :=
  if h : Pᶜ.Nonempty then
    let f := Pᶜ.min' h
    fun i => if i ∈ P then -A i f else if i = f then 1 else 0
  else 0

theorem reconstructed_rrefWitness {m r : ℕ} (rows : Fin r → Row m) :
    rrefWitness (pivotCoordinates rows) (rrefRow rows) = progressWitness rows := by
  unfold rrefWitness progressWitness pivotCoordinates
  dsimp only
  simp only [compl_compl]
  split_ifs with h
  · let f := (matrixState rows).free.min' h
    have hf : f ∈ (matrixState rows).free := Finset.min'_mem _ h
    funext i
    by_cases hi : i ∈ (matrixState rows).free
    · simp only [Finset.mem_compl, hi, not_true_eq_false, ↓reduceIte]
      exact (matrixState_identity rows i hi f hf).symm
    · have hfi : f ≠ i := ne_of_mem_of_not_mem hf hi
      simp [Finset.mem_compl, hi, rrefRow_apply, hf, f, hfi]
  · rfl

/-- Any genuine RREF of the input rows, without permuting columns, produces
exactly the same witness as the executable rational elimination. -/
theorem rrefWitness_eq_progressWitness {m r : ℕ} (rows : Fin r → Row m)
    (P : Finset (Fin m)) (A : Fin m → Row m) (hA : ReducedRows P A)
    (hspan : pivotRowSpan P A = Submodule.span ℚ (Set.range rows)) :
    rrefWitness P A = progressWitness rows := by
  have hu := reducedRows_unique P (pivotCoordinates rows) A (rrefRow rows) hA
    (rref_reduced rows) (hspan.trans (rref_same_rowSpan rows).symm)
  rcases hu with ⟨rfl, hrows⟩
  rw [← reconstructed_rrefWitness rows]
  unfold rrefWitness
  by_cases h : (pivotCoordinates rows)ᶜ.Nonempty
  · simp only [dif_pos h]
    funext i
    by_cases hi : i ∈ pivotCoordinates rows
    · simp only [if_pos hi, hrows i hi]
    · simp only [if_neg hi]
  · simp only [dif_neg h]

/-- For independent input rows, the reconstructed RREF has exactly the
input number of nonzero rows. -/
theorem rref_pivot_card {m r : ℕ} (rows : Fin r → Row m)
    (hindep : LinearIndependent ℚ rows) : (pivotCoordinates rows).card = r := by
  have hh := matrixState_card_exact rows hindep
  simp only [pivotCoordinates, Finset.card_compl, Fintype.card_fin]
  omega

/-- The sign-filtered progress set is exactly the one obtained by the
manuscript's RREF construction. -/
theorem rref_sign_set_eq_chooseProgressSet {m r : ℕ} (rows : Fin r → Row m)
    (P : Finset (Fin m)) (A : Fin m → Row m) (hA : ReducedRows P A)
    (hspan : pivotRowSpan P A = Submodule.span ℚ (Set.range rows)) :
    Finset.univ.filter (fun i => 0 < rrefWitness P A i) = chooseProgressSet rows := by
  rw [rrefWitness_eq_progressWitness rows P A hA hspan]
  rfl

end OneBit.RationalElimination
