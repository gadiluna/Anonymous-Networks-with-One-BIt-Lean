import OneBit.RationalElimination

/-! Completeness and canonical-coordinate properties of rational elimination.
These strengthen the executable solver's soundness and support size analysis. -/

namespace OneBit.RationalElimination

open scoped BigOperators

/-- The surviving columns reconstruct every solution of the processed rows. -/
def RepresentsKernel {m : ℕ} (rows : List (Row m)) (s : ElimState m) : Prop :=
  ∀ x : Row m, (∀ a ∈ rows, a ⬝ᵥ x = 0) → x = ∑ j ∈ s.free, x j • s.col j

theorem initial_reconstructs (m : ℕ) (x : Row m) :
    x = ∑ j ∈ (initial m).free, x j • (initial m).col j := by
  funext i
  simp [initial, Finset.sum_apply, Pi.single_apply]

theorem pivotStep_pivot_zero {m : ℕ} (s : ElimState m) (a : Row m) (p : Fin m)
    (hp : a ⬝ᵥ s.col p ≠ 0) : (pivotStep s a p).col p = 0 := by
  simp [pivotStep, div_self hp]

theorem pivotStep_reconstructs {m : ℕ} (s : ElimState m) (a x : Row m) (p : Fin m)
    (hp : p ∈ s.free) (hpnonzero : a ⬝ᵥ s.col p ≠ 0)
    (hx : x = ∑ j ∈ s.free, x j • s.col j) (hax : a ⬝ᵥ x = 0) :
    x = ∑ j ∈ (pivotStep s a p).free, x j • (pivotStep s a p).col j := by
  have hsumdot : (∑ j ∈ s.free, x j * (a ⬝ᵥ s.col j)) = 0 := by
    rw [hx, dotProduct_sum] at hax
    simpa only [dotProduct_smul, smul_eq_mul] using hax
  have hsum : (∑ j ∈ s.free, x j • (pivotStep s a p).col j) = x := by
    simp only [pivotStep, smul_sub, smul_smul, Finset.sum_sub_distrib]
    rw [← Finset.sum_smul]
    have hscalar : (∑ j ∈ s.free, x j * ((a ⬝ᵥ s.col j) / (a ⬝ᵥ s.col p))) = 0 := by
      simp_rw [← mul_div_assoc]
      rw [← Finset.sum_div, hsumdot, zero_div]
    rw [hscalar, zero_smul, sub_zero, ← hx]
  change x = ∑ j ∈ s.free.erase p, x j • (pivotStep s a p).col j
  rw [Finset.sum_erase_eq_sub hp, pivotStep_pivot_zero s a p hpnonzero,
    smul_zero, sub_zero, hsum]

theorem step_reconstructs {m : ℕ} (s : ElimState m) (a x : Row m)
    (hx : x = ∑ j ∈ s.free, x j • s.col j) (hax : a ⬝ᵥ x = 0) :
    x = ∑ j ∈ (step s a).free, x j • (step s a).col j := by
  unfold step
  rw [materialize_eq]
  split_ifs with hp
  · have hpinfo := Finset.mem_filter.mp (Finset.min'_mem (candidates s a) hp)
    exact pivotStep_reconstructs s a x _ hpinfo.1 hpinfo.2 hx hax
  · exact hx

theorem fold_reconstructs {m : ℕ} (rows : List (Row m)) (s : ElimState m) (x : Row m)
    (hx : x = ∑ j ∈ s.free, x j • s.col j)
    (hrows : ∀ a ∈ rows, a ⬝ᵥ x = 0) :
    x = ∑ j ∈ (rows.foldl step s).free, x j • (rows.foldl step s).col j := by
  induction rows generalizing s with
  | nil => exact hx
  | cons a rows ih =>
    apply ih (step s a)
    · exact step_reconstructs s a x hx (hrows a List.mem_cons_self)
    · exact fun b hb => hrows b (List.mem_cons_of_mem a hb)

/-- Every null vector is uniquely determined by its surviving free coordinates. -/
theorem matrixState_reconstructs {m r : ℕ} (rows : Fin r → Row m) (x : Row m)
    (hrows : ∀ k, rows k ⬝ᵥ x = 0) :
    x = ∑ j ∈ (matrixState rows).free, x j • (matrixState rows).col j := by
  apply fold_reconstructs (List.ofFn rows) (initial m) x (initial_reconstructs m x)
  intro a ha
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
  exact hrows k

/-- The zero-free-coordinate homogeneous system has only the zero solution. -/
theorem zero_of_rows_and_free_zero {m r : ℕ} (rows : Fin r → Row m) (x : Row m)
    (hrows : ∀ k, rows k ⬝ᵥ x = 0)
    (hfree : ∀ j ∈ (matrixState rows).free, x j = 0) : x = 0 := by
  rw [matrixState_reconstructs rows x hrows]
  apply Finset.sum_eq_zero
  intro j hj
  rw [hfree j hj, zero_smul]

/-- The computed columns are the unique vectors satisfying the input rows
and their specified coordinate-basis values on all remaining free coordinates. -/
theorem column_unique {m r : ℕ} (rows : Fin r → Row m) (f : Fin m)
    (hf : f ∈ (matrixState rows).free) (x : Row m)
    (hrows : ∀ k, rows k ⬝ᵥ x = 0)
    (hfree : ∀ j ∈ (matrixState rows).free, x j = if j = f then 1 else 0) :
    x = (matrixState rows).col f := by
  rw [matrixState_reconstructs rows x hrows]
  calc
    _ = ∑ j ∈ (matrixState rows).free, (if j = f then 1 else 0 : ℚ) •
        (matrixState rows).col j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hfree j hj]
    _ = _ := by simp [hf]

/-- Coordinate rows for the free coordinates pair as the identity with the
computed kernel columns. -/
theorem free_coordinate_pairing {m r : ℕ} (rows : Fin r → Row m)
    (z : ↥(matrixState rows).free → ℚ) (k : ↥(matrixState rows).free) :
    (∑ j, z j • (Pi.single j.val 1 : Row m)) ⬝ᵥ (matrixState rows).col k.val = z k := by
  have hpair : ∀ j : ↥(matrixState rows).free, (matrixState rows).col k.val j.val =
      if j = k then 1 else 0 := by
    intro j
    simpa only [Subtype.val_inj] using
      matrixState_identity rows j.val j.property k.val k.property
  rw [sum_dotProduct]
  simp_rw [smul_dotProduct, single_dotProduct, one_mul, hpair]
  simp

/-- Completing the input rows by the free-coordinate equations yields an
independent family. This matrix completion is used only in the analysis. -/
def completionRows {m r : ℕ} (rows : Fin r → Row m) :
    (Fin r ⊕ ↥(matrixState rows).free) → Row m :=
  Sum.elim rows (fun j => Pi.single j.val 1)

theorem completionRows_independent {m r : ℕ} (rows : Fin r → Row m)
    (hrows : LinearIndependent ℚ rows) : LinearIndependent ℚ (completionRows rows) := by
  apply Fintype.linearIndependent_iff.mpr
  intro z hz
  have hparts : (∑ k : Fin r, z (Sum.inl k) • rows k) +
      (∑ j : ↥(matrixState rows).free, z (Sum.inr j) • (Pi.single j.val 1 : Row m)) = 0 := by
    simpa only [Fintype.sum_sum_type, completionRows, Sum.elim_inl, Sum.elim_inr] using hz
  have hfreezero : ∀ j : ↥(matrixState rows).free, z (Sum.inr j) = 0 := by
    intro j
    have hdot := congrArg (fun v : Row m => v ⬝ᵥ (matrixState rows).col j.val) hparts
    rw [add_dotProduct, free_coordinate_pairing, zero_dotProduct, sum_dotProduct] at hdot
    simp_rw [smul_dotProduct, matrixState_annihilates rows _ _ j.property, smul_zero] at hdot
    simpa only [Finset.sum_const_zero, zero_add] using hdot
  have hrowzero : ∀ k : Fin r, z (Sum.inl k) = 0 := by
    apply Fintype.linearIndependent_iff.mp hrows
    simpa only [hfreezero, zero_smul, Finset.sum_const_zero, add_zero] using hparts
  intro k
  cases k with
  | inl k => exact hrowzero k
  | inr j => exact hfreezero j

/-- Independent input rows remove exactly one free coordinate per row. -/
theorem matrixState_card_exact {m r : ℕ} (rows : Fin r → Row m)
    (hrows : LinearIndependent ℚ rows) : (matrixState rows).free.card + r = m := by
  have hdim := (Submodule.span ℚ (Set.range (completionRows rows))).finrank_le
  rw [finrank_span_eq_card (completionRows_independent rows hrows), Module.finrank_pi] at hdim
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe] at hdim
  have hlower := matrixState_card_bound rows
  omega

/-- Real independence of rational rows implies rational independence. -/
theorem rational_independent_of_real {m r : ℕ} (rows : Fin r → Row m)
    (hrows : LinearIndependent ℝ (fun k i => (rows k i : ℝ))) :
    LinearIndependent ℚ rows := by
  apply Fintype.linearIndependent_iff.mpr
  intro z hz k
  have hzreal : (∑ j : Fin r, (z j : ℝ) • (fun i => (rows j i : ℝ))) = 0 := by
    funext i
    have hh := congrArg (fun x : Row m => (x i : ℝ)) hz
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_sum,
      Rat.cast_mul, Pi.zero_apply, Rat.cast_zero] using hh
  have hz0 := Fintype.linearIndependent_iff.mp hrows (fun j => (z j : ℝ)) hzreal k
  exact_mod_cast hz0

/-- An index equivalence used solely to analyze the square completed system. -/
noncomputable def completionEquiv {m r : ℕ} (rows : Fin r → Row m)
    (hrows : LinearIndependent ℚ rows) : Fin m ≃ (Fin r ⊕ ↥(matrixState rows).free) :=
  Fintype.equivOfCardEq (by
    have hh := matrixState_card_exact rows hrows
    simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_coe]
    omega)

noncomputable def completionMatrix {m r : ℕ} (rows : Fin r → Row m)
    (hrows : LinearIndependent ℚ rows) : Matrix (Fin m) (Fin m) ℚ :=
  fun i => completionRows rows (completionEquiv rows hrows i)

/-- The original rows and free-coordinate rows form an invertible system. -/
theorem completionMatrix_isUnit {m r : ℕ} (rows : Fin r → Row m)
    (hrows : LinearIndependent ℚ rows) : IsUnit (completionMatrix rows hrows) := by
  apply Matrix.linearIndependent_rows_iff_isUnit.mp
  exact (completionRows_independent rows hrows).comp
    (completionEquiv rows hrows) (completionEquiv rows hrows).injective

theorem completionMatrix_det_ne_zero {m r : ℕ} (rows : Fin r → Row m)
    (hrows : LinearIndependent ℚ rows) : (completionMatrix rows hrows).det ≠ 0 := by
  exact isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det _).mp (completionMatrix_isUnit rows hrows))

noncomputable def completionRHS {m r : ℕ} (rows : Fin r → Row m)
    (hrows : LinearIndependent ℚ rows) (f : Fin m) : Row m :=
  fun i => match completionEquiv rows hrows i with
    | Sum.inl _ => 0
    | Sum.inr j => if j.val = f then 1 else 0

/-- Every right-hand-side entry is a bit, independently of the input sizes. -/
theorem completionRHS_zero_or_one {m r : ℕ} (rows : Fin r → Row m)
    (hrows : LinearIndependent ℚ rows) (f i : Fin m) :
    completionRHS rows hrows f i = 0 ∨ completionRHS rows hrows f i = 1 := by
  unfold completionRHS
  cases completionEquiv rows hrows i with
  | inl k => simp
  | inr j => by_cases hj : j.val = f <;> simp [hj]

/-- The stored kernel column solves the actual completed system. -/
theorem completionMatrix_mulVec_column {m r : ℕ} (rows : Fin r → Row m)
    (hrows : LinearIndependent ℚ rows) (f : Fin m)
    (hf : f ∈ (matrixState rows).free) :
    (completionMatrix rows hrows).mulVec ((matrixState rows).col f) =
      completionRHS rows hrows f := by
  funext i
  unfold Matrix.mulVec completionMatrix completionRHS completionRows
  cases he : completionEquiv rows hrows i with
  | inl k => simpa only [he, Sum.elim_inl] using matrixState_annihilates rows k f hf
  | inr j =>
    simpa only [he, Sum.elim_inr, single_dotProduct, one_mul] using
      matrixState_identity rows j.val j.property f hf

/-- Every stored surviving entry is a ratio of two determinants of size `m`,
whose entries are input coefficients or 0/1. This is an invariant of the
actual elimination output, not an assumed rational operand-size bound. -/
theorem column_eq_determinant_ratio {m r : ℕ} (rows : Fin r → Row m)
    (hrows : LinearIndependent ℚ rows) (f : Fin m)
    (hf : f ∈ (matrixState rows).free) (i : Fin m) :
    (matrixState rows).col f i =
      ((completionMatrix rows hrows).updateCol i (completionRHS rows hrows f)).det /
        (completionMatrix rows hrows).det := by
  let A := completionMatrix rows hrows
  let b := completionRHS rows hrows f
  have hA : A.det ≠ 0 := completionMatrix_det_ne_zero rows hrows
  have hinj : Function.Injective A.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr (completionMatrix_isUnit rows hrows)
  have hv : (matrixState rows).col f = A.det⁻¹ • A.cramer b := by
    apply hinj
    rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ hA, one_smul]
    exact completionMatrix_mulVec_column rows hrows f hf
  have hi := congrFun hv i
  simpa only [Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply, div_eq_mul_inv, mul_comm] using hi

end OneBit.RationalElimination
