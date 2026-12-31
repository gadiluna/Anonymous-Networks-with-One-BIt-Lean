import OneBit.Algebra

/-!
# Deterministic rational nullspace elimination

The algorithm starts with the coordinate basis. For each ordered input row,
it chooses the least surviving coordinate with a nonzero pairing, eliminates
that coordinate, and updates the remaining kernel columns by exact rational
row operations. Its inputs are only the rational rows and their dimensions.
-/

namespace OneBit.RationalElimination

open scoped BigOperators

abbrev Row (m : ℕ) := Fin m → ℚ

structure ElimState (m : ℕ) where
  free : Finset (Fin m)
  col : Fin m → Row m

def initial (m : ℕ) : ElimState m where
  free := Finset.univ
  col j := Pi.single j 1

def candidates {m : ℕ} (s : ElimState m) (a : Row m) : Finset (Fin m) :=
  s.free.filter (fun j => a ⬝ᵥ s.col j ≠ 0)

def pivotStep {m : ℕ} (s : ElimState m) (a : Row m) (p : Fin m) : ElimState m where
  free := s.free.erase p
  col j := s.col j - ((a ⬝ᵥ s.col j) / (a ⬝ᵥ s.col p)) • s.col p

/-- Eagerly materialize every rational matrix entry. The returned function
closes over finite vectors, preventing recursive re-evaluation of old columns. -/
def materialize {m : ℕ} (s : ElimState m) : ElimState m where
  free := s.free
  col := let data := Vector.ofFn (fun j => Vector.ofFn (s.col j))
    fun j i => (data.get j).get i

@[simp] theorem materialize_eq {m : ℕ} (s : ElimState m) : materialize s = s := by
  cases s with
  | mk free col =>
    unfold materialize
    congr 1
    funext j i
    simp

def step {m : ℕ} (s : ElimState m) (a : Row m) : ElimState m :=
  materialize (if hp : (candidates s a).Nonempty then
    pivotStep s a ((candidates s a).min' hp)
  else s)

def reduce {m : ℕ} (rows : List (Row m)) : ElimState m :=
  rows.foldl step (initial m)

/-- Surviving columns still have identity coordinates on the surviving
free-coordinate set. This guarantees an explicit 1 and explicit zeros. -/
def FreeIdentity {m : ℕ} (s : ElimState m) : Prop :=
  ∀ i ∈ s.free, ∀ j ∈ s.free, s.col j i = if i = j then 1 else 0

/-- A row already processed annihilates every surviving kernel column. -/
def Annihilates {m : ℕ} (a : Row m) (s : ElimState m) : Prop :=
  ∀ j ∈ s.free, a ⬝ᵥ s.col j = 0

theorem initial_identity (m : ℕ) : FreeIdentity (initial m) := by
  intro i hi j hj
  simp [initial, Pi.single_apply]

theorem pivotStep_free_subset {m : ℕ} (s : ElimState m) (a : Row m) (p : Fin m) :
    (pivotStep s a p).free ⊆ s.free := Finset.erase_subset _ _

theorem step_free_subset {m : ℕ} (s : ElimState m) (a : Row m) :
    (step s a).free ⊆ s.free := by
  unfold step
  rw [materialize_eq]
  split_ifs
  · exact pivotStep_free_subset s a _
  · exact Finset.Subset.refl _

theorem step_card_bound {m : ℕ} (s : ElimState m) (a : Row m) :
    s.free.card ≤ (step s a).free.card + 1 := by
  unfold step
  rw [materialize_eq]
  split_ifs with hp
  · have hmem := Finset.min'_mem (candidates s a) hp
    have hpfree : (candidates s a).min' hp ∈ s.free := (Finset.mem_filter.mp hmem).1
    simp only [pivotStep, Finset.card_erase_of_mem hpfree]
    have hpos := Finset.card_pos.mpr ⟨_, hpfree⟩
    omega
  · omega

theorem pivotStep_identity {m : ℕ} (s : ElimState m) (a : Row m) (p : Fin m)
    (hs : FreeIdentity s) (hp : p ∈ s.free) : FreeIdentity (pivotStep s a p) := by
  intro i hi j hj
  have hip : i ≠ p := (Finset.mem_erase.mp hi).1
  have hiold : i ∈ s.free := (Finset.mem_erase.mp hi).2
  have hjold : j ∈ s.free := (Finset.mem_erase.mp hj).2
  simp [pivotStep, hs i hiold j hjold, hs i hiold p hp, hip]

theorem step_identity {m : ℕ} (s : ElimState m) (a : Row m)
    (hs : FreeIdentity s) : FreeIdentity (step s a) := by
  unfold step
  rw [materialize_eq]
  split_ifs with hp
  · exact pivotStep_identity s a _ hs
      (Finset.mem_filter.mp (Finset.min'_mem (candidates s a) hp)).1
  · exact hs

theorem pivotStep_preserves {m : ℕ} (s : ElimState m) (a b : Row m) (p : Fin m)
    (hb : Annihilates b s) (hp : p ∈ s.free) : Annihilates b (pivotStep s a p) := by
  intro j hj
  have hjold : j ∈ s.free := (Finset.mem_erase.mp hj).2
  change b ⬝ᵥ (s.col j - ((a ⬝ᵥ s.col j) / (a ⬝ᵥ s.col p)) • s.col p) = 0
  rw [dotProduct_sub, dotProduct_smul, hb j hjold, hb p hp]
  simp

theorem step_preserves {m : ℕ} (s : ElimState m) (a b : Row m)
    (hb : Annihilates b s) : Annihilates b (step s a) := by
  unfold step
  rw [materialize_eq]
  split_ifs with hp
  · exact pivotStep_preserves s a b _ hb
      (Finset.mem_filter.mp (Finset.min'_mem (candidates s a) hp)).1
  · exact hb

theorem pivotStep_annihilates {m : ℕ} (s : ElimState m) (a : Row m) (p : Fin m)
    (hp : a ⬝ᵥ s.col p ≠ 0) : Annihilates a (pivotStep s a p) := by
  intro j hj
  change a ⬝ᵥ (s.col j - ((a ⬝ᵥ s.col j) / (a ⬝ᵥ s.col p)) • s.col p) = 0
  rw [dotProduct_sub, dotProduct_smul]
  simp only [smul_eq_mul, div_mul_cancel₀ _ hp, sub_self]

theorem step_annihilates {m : ℕ} (s : ElimState m) (a : Row m) :
    Annihilates a (step s a) := by
  unfold step
  rw [materialize_eq]
  split_ifs with hp
  · exact pivotStep_annihilates s a _
      (Finset.mem_filter.mp (Finset.min'_mem (candidates s a) hp)).2
  · intro j hj
    by_contra hbad
    exact hp ⟨j, Finset.mem_filter.mpr ⟨hj, hbad⟩⟩

theorem fold_identity {m : ℕ} (rows : List (Row m)) (s : ElimState m)
    (hs : FreeIdentity s) : FreeIdentity (rows.foldl step s) := by
  induction rows generalizing s with
  | nil => exact hs
  | cons a rows ih => exact ih (step s a) (step_identity s a hs)

theorem fold_preserves {m : ℕ} (rows : List (Row m)) (s : ElimState m) (a : Row m)
    (ha : Annihilates a s) : Annihilates a (rows.foldl step s) := by
  induction rows generalizing s with
  | nil => exact ha
  | cons b rows ih => exact ih (step s b) (step_preserves s b a ha)

theorem fold_annihilates {m : ℕ} (rows : List (Row m)) (s : ElimState m)
    {a : Row m} (ha : a ∈ rows) : Annihilates a (rows.foldl step s) := by
  induction rows generalizing s with
  | nil => simp at ha
  | cons b rows ih =>
    rcases List.mem_cons.mp ha with hab | htail
    · subst b
      exact fold_preserves rows (step s a) a (step_annihilates s a)
    · exact ih (step s b) htail

theorem fold_card_bound {m : ℕ} (rows : List (Row m)) (s : ElimState m) :
    s.free.card ≤ (rows.foldl step s).free.card + rows.length := by
  induction rows generalizing s with
  | nil => simp
  | cons a rows ih =>
    have hfirst := step_card_bound s a
    have htail := ih (step s a)
    simp only [List.foldl_cons, List.length_cons]
    omega

/-- Elimination runs over the supplied ordered rational rows. -/
def matrixState {m r : ℕ} (rows : Fin r → Row m) : ElimState m :=
  reduce (List.ofFn rows)

theorem matrixState_identity {m r : ℕ} (rows : Fin r → Row m) :
    FreeIdentity (matrixState rows) :=
  fold_identity (List.ofFn rows) (initial m) (initial_identity m)

theorem matrixState_annihilates {m r : ℕ} (rows : Fin r → Row m) (k : Fin r) :
    Annihilates (rows k) (matrixState rows) := by
  apply fold_annihilates (List.ofFn rows) (initial m)
  exact List.mem_ofFn.mpr ⟨k, rfl⟩

theorem matrixState_card_bound {m r : ℕ} (rows : Fin r → Row m) :
    m ≤ (matrixState rows).free.card + r := by
  have hh := fold_card_bound (List.ofFn rows) (initial m)
  simpa only [matrixState, reduce, initial, Finset.card_univ, Fintype.card_fin, List.length_ofFn] using hh

/-- The first surviving kernel column, or zero when no free coordinate remains. -/
def progressWitness {m r : ℕ} (rows : Fin r → Row m) : Row m :=
  let s := matrixState rows
  if h : s.free.Nonempty then
    s.col (s.free.min' h)
  else 0

/-- The actual deterministic progress-set selector; no population vector is input. -/
def chooseProgressSet {m r : ℕ} (rows : Fin r → Row m) : Finset (Fin m) :=
  let q := progressWitness rows
  Finset.univ.filter (fun i => 0 < q i)

/-- An exact rational normalized nullspace solution. Its nonzero denominator
is established below under the algorithm's final rank assumptions. -/
def normalizedSolution {m r : ℕ} (rows : Fin r → Row m) : Row m :=
  let q := progressWitness rows
  let total := ∑ j, q j
  fun i => q i / total

theorem progressWitness_annihilates {m r : ℕ} (rows : Fin r → Row m) (k : Fin r) :
    rows k ⬝ᵥ progressWitness rows = 0 := by
  unfold progressWitness
  dsimp only
  split_ifs with h
  · exact matrixState_annihilates rows k _ (Finset.min'_mem _ h)
  · simp

/-- The computed witness has a certified free coordinate equal to 1. -/
theorem progressWitness_one {m r : ℕ} (rows : Fin r → Row m) (hsize : r + 1 ≤ m) :
    ∃ f ∈ (matrixState rows).free, progressWitness rows f = 1 ∧
      ∀ g ∈ (matrixState rows).free, g ≠ f → progressWitness rows g = 0 := by
  have hcard := matrixState_card_bound rows
  have hnonempty : (matrixState rows).free.Nonempty := Finset.card_pos.mp (by omega)
  let f := (matrixState rows).free.min' hnonempty
  have hf : f ∈ (matrixState rows).free := Finset.min'_mem _ hnonempty
  refine ⟨f, hf, ?_, ?_⟩
  · have hh := matrixState_identity rows f hf f hf
    simpa [progressWitness, hnonempty, f] using hh
  · intro g hg hgf
    have hh := matrixState_identity rows g hg f hf
    simpa [progressWitness, hnonempty, f, hgf] using hh

/-- With at least two free coordinates, the computed witness has both the
specified 1 and another free coordinate equal to zero. -/
theorem progressWitness_one_zero {m r : ℕ} (rows : Fin r → Row m)
    (hsize : r + 2 ≤ m) :
    ∃ f g : Fin m, progressWitness rows f = 1 ∧ progressWitness rows g = 0 := by
  obtain ⟨f, hf, hfone, hothers⟩ := progressWitness_one rows (by omega)
  have hc := matrixState_card_bound rows
  obtain ⟨g, hg, hgf⟩ := Finset.exists_mem_ne (s := (matrixState rows).free) (by omega) f
  exact ⟨f, g, hfone, hothers g hg hgf⟩

/-- Orthogonality to the input rows extends to their real linear span. -/
theorem real_span_annihilates {m r : ℕ} (rows : Fin r → Row m) {q : Fin m → ℝ}
    (hq : ∀ k, (fun i => (rows k i : ℝ)) ⬝ᵥ q = 0) :
    ∀ a ∈ Submodule.span ℝ (Set.range (fun k i => (rows k i : ℝ))), a ⬝ᵥ q = 0 := by
  let f : (Fin m → ℝ) →ₗ[ℝ] ℝ := (dotProductBilin ℝ ℝ).flip q
  have hle : Submodule.span ℝ (Set.range (fun k i => (rows k i : ℝ))) ≤ f.ker := by
    apply Submodule.span_le.mpr
    rintro a ⟨k, rfl⟩
    exact hq k
  exact fun a ha => hle ha

theorem progressWitness_annihilates_real {m r : ℕ} (rows : Fin r → Row m) (k : Fin r) :
    (fun i => (rows k i : ℝ)) ⬝ᵥ (fun i => (progressWitness rows i : ℝ)) = 0 := by
  have hh := congrArg (fun x : ℚ => (x : ℝ)) (progressWitness_annihilates rows k)
  simpa only [dotProduct, Rat.cast_sum, Rat.cast_mul, Rat.cast_zero] using hh

/-- Correctness of the executable rational progress selector. Positivity of
`c` is used only in the proof and is not an input to the algorithm. -/
theorem progress_correct {m r : ℕ} (rows : Fin r → Row m)
    (hsize : r + 2 ≤ m) (c : Fin m → ℝ) (hc : ∀ i, 0 < c i)
    (hvalid : ∀ k, (fun i => (rows k i : ℝ)) ⬝ᵥ c = 0) :
    Algebra.IsProgressSet
      (Submodule.span ℝ (Set.range (fun k i => (rows k i : ℝ))))
      (↑(chooseProgressSet rows) : Set (Fin m)) := by
  obtain ⟨f, g, hf, hg⟩ := progressWitness_one_zero rows hsize
  have hfr : (progressWitness rows f : ℝ) = 1 := by exact_mod_cast hf
  have hgr : (progressWitness rows g : ℝ) = 0 := by exact_mod_cast hg
  have hset : (↑(chooseProgressSet rows) : Set (Fin m)) =
      {i | 0 < (progressWitness rows i : ℝ)} := by
    ext i
    simp [chooseProgressSet]
  rw [hset]
  exact Algebra.progressSet_of_two_free_coordinates _ hc
    (real_span_annihilates rows hvalid)
    (real_span_annihilates rows (progressWitness_annihilates_real rows)) hfr hgr

/-- Under final rank, the rational normalization denominator cannot vanish. -/
theorem normalization_denominator_ne_zero {m r : ℕ} (rows : Fin r → Row m)
    (hsize : r + 1 = m)
    (hindep : LinearIndependent ℝ (fun k i => (rows k i : ℝ)))
    (c : Fin m → ℝ) (hc : ∀ i, 0 < c i)
    (hvalid : ∀ k, (fun i => (rows k i : ℝ)) ⬝ᵥ c = 0) :
    (∑ i, progressWitness rows i) ≠ 0 := by
  obtain ⟨f, hf, hfone, hothers⟩ := progressWitness_one rows hsize.le
  have hcne : c ≠ 0 := by
    intro hh
    have hcf := hc f
    simp only [hh, Pi.zero_apply, lt_self_iff_false] at hcf
  let L := Submodule.span ℝ (Set.range (fun k i => (rows k i : ℝ)))
  have hrank : Module.finrank ℝ L + 1 = Fintype.card (Fin m) := by
    simp only [L, finrank_span_eq_card hindep, Fintype.card_fin]
    exact hsize
  obtain ⟨t, ht⟩ := Algebra.nullspace_eq_line L hcne (real_span_annihilates rows hvalid)
    hrank (real_span_annihilates rows (progressWitness_annihilates_real rows))
  have htne : t ≠ 0 := by
    intro hzero
    have hh := congrFun ht f
    simp only [hzero, zero_smul, Pi.zero_apply, hfone, Rat.cast_one] at hh
    norm_num at hh
  have hsumc : 0 < ∑ i, c i := by
    apply Finset.sum_pos_iff_of_nonneg (fun i _ => (hc i).le) |>.mpr
    exact ⟨f, Finset.mem_univ f, hc f⟩
  have hsumq : (∑ i, (progressWitness rows i : ℝ)) ≠ 0 := by
    have heq : (∑ i, (progressWitness rows i : ℝ)) = t * ∑ i, c i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      exact (congrFun ht i).symm
    rw [heq]
    exact mul_ne_zero htne (ne_of_gt hsumc)
  intro hz
  apply hsumq
  have hh := congrArg (fun x : ℚ => (x : ℝ)) hz
  simpa only [Rat.cast_sum, Rat.cast_zero] using hh

/-- The normalized solver annihilates the rational input equations exactly. -/
theorem normalizedSolution_annihilates {m r : ℕ} (rows : Fin r → Row m) (k : Fin r) :
    rows k ⬝ᵥ normalizedSolution rows = 0 := by
  unfold normalizedSolution dotProduct
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div]
  change (rows k ⬝ᵥ progressWitness rows) / _ = 0
  rw [progressWitness_annihilates, zero_div]

/-- Correctness of the actual rational normalized solver, not merely existence
of a normalized real solution. -/
theorem normalized_correct {m r : ℕ} (rows : Fin r → Row m)
    (hsize : r + 1 = m)
    (hindep : LinearIndependent ℝ (fun k i => (rows k i : ℝ)))
    (c : Fin m → ℝ) (hc : ∀ i, 0 < c i)
    (hvalid : ∀ k, (fun i => (rows k i : ℝ)) ⬝ᵥ c = 0) :
    (fun i => (normalizedSolution rows i : ℝ)) = fun i => c i / ∑ j, c j := by
  have hden := normalization_denominator_ne_zero rows hsize hindep c hc hvalid
  have hnormQ : ∑ i, normalizedSolution rows i = 1 := by
    simp only [normalizedSolution, ← Finset.sum_div, div_self hden]
  have hnormR : ∑ i, (normalizedSolution rows i : ℝ) = 1 := by
    exact_mod_cast hnormQ
  have hsolR : ∀ k, (fun i => (rows k i : ℝ)) ⬝ᵥ
      (fun i => (normalizedSolution rows i : ℝ)) = 0 := by
    intro k
    have hh := congrArg (fun x : ℚ => (x : ℝ)) (normalizedSolution_annihilates rows k)
    simpa only [dotProduct, Rat.cast_sum, Rat.cast_mul, Rat.cast_zero] using hh
  have hmpos : 0 < m := by omega
  let f : Fin m := ⟨0, hmpos⟩
  have hsumc : (∑ i, c i) ≠ 0 := by
    have hp : 0 < ∑ i, c i :=
      (Finset.sum_pos_iff_of_nonneg (fun i _ => (hc i).le)).mpr
        ⟨f, Finset.mem_univ f, hc f⟩
    exact ne_of_gt hp
  apply Algebra.normalized_solution_unique _ hsumc
    (real_span_annihilates rows hvalid) ?_ (real_span_annihilates rows hsolR) hnormR
  simp only [finrank_span_eq_card hindep, Fintype.card_fin]
  exact hsize

end OneBit.RationalElimination
