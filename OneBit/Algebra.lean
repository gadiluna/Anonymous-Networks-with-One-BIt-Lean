import Mathlib

/-!
# Algebra behind the manuscript's constraint and progress-set arguments

All coordinates are real numbers. `SignCone` is the manuscript's `K_S`.
The results here certify the finite-dimensional algebra; distributed
synchronization and rational bit-complexity are separate claims.
-/

namespace OneBit.Algebra

open scoped BigOperators

variable {I J K : Type*} [Fintype I] [Fintype J]

/-- The closed orthant specified by a set of positive coordinates. -/
def SignCone (S : Set I) (a : I → ℝ) : Prop :=
  (∀ i ∈ S, 0 ≤ a i) ∧ (∀ i ∉ S, a i ≤ 0)

/-- A progress set has no nonzero old constraint in its sign cone. -/
def IsProgressSet (L : Submodule ℝ (I → ℝ)) (S : Set I) : Prop :=
  S.Nonempty ∧ S ≠ Set.univ ∧ ∀ a ∈ L, SignCone S a → a = 0

/-- A nonzero vector orthogonal to a strictly positive vector has a
strictly positive coordinate. This is the elementary implication used
in the manuscript's progress-set proof. -/
theorem exists_positive_of_orthogonal_positive
    {a c : I → ℝ} (hc : ∀ i, 0 < c i) (hac : a ⬝ᵥ c = 0)
    (ha : a ≠ 0) : ∃ i, 0 < a i := by
  by_contra hn
  have hnonpos : ∀ i, a i ≤ 0 := by simpa using hn
  have hprod : ∀ i, a i * c i = 0 := by
    have hh := (Finset.sum_eq_zero_iff_of_nonpos
      (s := Finset.univ) (f := fun i => a i * c i)
      (fun i _ => mul_nonpos_of_nonpos_of_nonneg (hnonpos i) (hc i).le)).mp hac
    exact fun i => hh i (Finset.mem_univ i)
  apply ha
  funext i
  exact (mul_eq_zero.mp (hprod i)).resolve_right (ne_of_gt (hc i))

/-- Orthogonality to a witness `q` excludes every nonzero vector in the
orthant determined by its strictly positive coordinates. -/
theorem signCone_eq_zero_of_orthogonal
    {a c q : I → ℝ} (hc : ∀ i, 0 < c i)
    (hac : a ⬝ᵥ c = 0) (haq : a ⬝ᵥ q = 0)
    (ha : SignCone {i | 0 < q i} a) : a = 0 := by
  by_contra hne
  obtain ⟨i, hi⟩ := exists_positive_of_orthogonal_positive hc hac hne
  have hqi : 0 < q i := by
    by_contra h
    have := ha.2 i h
    linarith
  have hnonneg : ∀ j, 0 ≤ a j * q j := by
    intro j
    by_cases hj : 0 < q j
    · exact mul_nonneg (ha.1 j hj) hj.le
    · exact mul_nonneg_of_nonpos_of_nonpos (ha.2 j hj) (le_of_not_gt hj)
  have hpos : 0 < a ⬝ᵥ q := by
    exact (Finset.sum_pos_iff_of_nonneg
      (s := Finset.univ) (f := fun j => a j * q j)
      (fun j _ => hnonneg j)).mpr ⟨i, Finset.mem_univ i, mul_pos hi hqi⟩
  linarith

/-- The sign pattern of a nullspace witness with a positive and a
nonpositive coordinate is a nonempty proper progress set. -/
theorem progressSet_of_witness
    (L : Submodule ℝ (I → ℝ)) {c q : I → ℝ}
    (hc : ∀ i, 0 < c i)
    (hLc : ∀ a ∈ L, a ⬝ᵥ c = 0)
    (hLq : ∀ a ∈ L, a ⬝ᵥ q = 0)
    (hpos : ∃ i, 0 < q i) (hnonpos : ∃ i, q i ≤ 0) :
    IsProgressSet L {i | 0 < q i} := by
  refine ⟨hpos, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hnonpos
    intro heq
    have : i ∈ ({i | 0 < q i} : Set I) := by rw [heq]; trivial
    exact (not_lt_of_ge hi) this
  · intro a ha hcone
    exact signCone_eq_zero_of_orthogonal hc (hLc a ha) (hLq a ha) hcone

/-- Copy an old coefficient to each refined child. -/
def lift (parent : J → I) : (I → ℝ) →ₗ[ℝ] (J → ℝ) where
  toFun a j := a (parent j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype I] [Fintype J] in
@[simp] theorem lift_apply (parent : J → I) (a : I → ℝ) (j : J) :
    lift parent a j = a (parent j) := rfl

omit [Fintype I] [Fintype J] in
/-- Every old class having a child makes coefficient lifting injective. -/
theorem lift_injective {parent : J → I} (hp : Function.Surjective parent) :
    Function.Injective (lift parent) := by
  intro a b hab
  funext i
  obtain ⟨j, rfl⟩ := hp i
  exact congrFun hab j

omit [Fintype I] [Fintype J] in
/-- Consequently refinement preserves linear independence. -/
theorem lift_linearIndependent {parent : J → I} (hp : Function.Surjective parent)
    {v : K → (I → ℝ)} (hv : LinearIndependent ℝ v) :
    LinearIndependent ℝ (fun k => lift parent (v k)) := by
  exact hv.map' (lift parent) (LinearMap.ker_eq_bot.mpr (lift_injective hp))

/-- Refined class masses sum to the mass of their parent. -/
def parentMass [DecidableEq I] (parent : J → I) (c' : J → ℝ) (i : I) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => parent j = i), c' j

/-- Lifting exactly preserves the pairing with the class-size vector. -/
theorem lift_dot_parentMass [DecidableEq I] (parent : J → I)
    (a : I → ℝ) (c' : J → ℝ) :
    lift parent a ⬝ᵥ c' = a ⬝ᵥ parentMass parent c' := by
  unfold dotProduct parentMass
  simp only [lift_apply]
  simp_rw [Finset.mul_sum]
  have hf := Finset.sum_fiberwise Finset.univ parent (fun j => a (parent j) * c' j)
  rw [← hf]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have hp : parent j = i := (Finset.mem_filter.mp hj).2
  simp [hp]

/-- Any valid old constraint remains valid after refinement. -/
theorem lift_preserves_constraint [DecidableEq I] (parent : J → I)
    {a c : I → ℝ} {c' : J → ℝ}
    (hc : c = parentMass parent c') (ha : a ⬝ᵥ c = 0) :
    lift parent a ⬝ᵥ c' = 0 := by
  rw [lift_dot_parentMass, ← hc, ha]

omit [Fintype I] [Fintype J] in
/-- A nonzero refined vector in the required sign cone cannot be in the
lifted span of the old constraints. This is the independence argument
at the end of correctness of ConstraintRound. -/
theorem new_constraint_not_mem_lifted
    {parent : J → I} (hp : Function.Surjective parent)
    (L : Submodule ℝ (I → ℝ)) {S : Set I} (hS : IsProgressSet L S)
    {a : J → ℝ} (ha : a ≠ 0)
    (hcone : SignCone (parent ⁻¹' S) a) : a ∉ L.map (lift parent) := by
  intro hmem
  obtain ⟨b, hb, hba⟩ := Submodule.mem_map.mp hmem
  have hbcone : SignCone S b := by
    constructor
    · intro i hi
      obtain ⟨j, rfl⟩ := hp i
      have hh := hcone.1 j hi
      simpa [← hba] using hh
    · intro i hi
      obtain ⟨j, rfl⟩ := hp i
      have hh := hcone.2 j hi
      simpa [← hba] using hh
  have hb0 := hS.2.2 b hb hbcone
  apply ha
  rw [← hba, hb0, map_zero]

omit [Fintype I] [Fintype J] in
/-- Assigning the manuscript's signs to nonnegative opposite-side counts
puts the new vector in precisely the required sign cone. -/
theorem signed_counts_in_cone (parent : J → I) (S : Set I)
    [DecidablePred (· ∈ S)] (h : J → ℝ) (hh : ∀ j, 0 ≤ h j) :
    SignCone (parent ⁻¹' S) (fun j => if parent j ∈ S then h j else -h j) := by
  constructor
  · intro j hj
    simp only [Set.mem_preimage] at hj
    simp [hj, hh j]
  · intro j hj
    simp only [Set.mem_preimage] at hj
    simp [hj, hh j]

omit [Fintype I] [Fintype J] in
/-- A positive observed crossing count ensures the new constraint is nonzero. -/
theorem signed_counts_ne_zero (parent : J → I) (S : Set I)
    [DecidablePred (· ∈ S)] (h : J → ℝ) (hh : ∃ j, 0 < h j) :
    (fun j => if parent j ∈ S then h j else -h j) ≠ (0 : J → ℝ) := by
  obtain ⟨j, hj⟩ := hh
  intro heq
  have he := congrFun heq j
  by_cases hs : parent j ∈ S <;> simp [hs] at he <;> linarith

omit [Fintype I] in
/-- Double counting crossing edges. This holds for any symmetric weight
matrix, and hence for the zero/one adjacency matrix of an undirected graph. -/
theorem cut_weight_double_count (S : Finset I) (T : Finset I)
    (w : I → I → ℝ) (hw : ∀ i j, w i j = w j i) :
    (∑ i ∈ S, ∑ j ∈ T, w i j) = ∑ j ∈ T, ∑ i ∈ S, w j i := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  exact hw i j

/-- The standard coordinate pairing is nondegenerate. -/
theorem dotProductBilin_nondegenerate :
    (dotProductBilin ℝ ℝ : (I → ℝ) →ₗ[ℝ] (I → ℝ) →ₗ[ℝ] ℝ).Nondegenerate := by
  classical
  constructor
  · intro x hx
    funext i
    have hh : x ⬝ᵥ Pi.single i 1 = 0 := hx (Pi.single i 1)
    simpa using hh
  · intro x hx
    funext i
    have hh : Pi.single i 1 ⬝ᵥ x = 0 := hx (Pi.single i 1)
    simpa using hh

/-- Any orthogonal solution space of dimension at least two contains a
nonzero vector vanishing at any specified coordinate. -/
theorem exists_null_witness_with_zero
    (L : Submodule ℝ (I → ℝ)) (i₀ : I)
    (hdim : Module.finrank ℝ L + 2 ≤ Fintype.card I) :
    ∃ q : I → ℝ, q ≠ 0 ∧ q i₀ = 0 ∧ ∀ a ∈ L, a ⬝ᵥ q = 0 := by
  let B : LinearMap.BilinForm ℝ (I → ℝ) := dotProductBilin ℝ ℝ
  let W := B.orthogonal L
  have hW : 2 ≤ Module.finrank ℝ W := by
    have hh := LinearMap.BilinForm.finrank_orthogonal
      (B := B) dotProductBilin_nondegenerate L
    rw [Module.finrank_pi] at hh
    change Module.finrank ℝ W = _ at hh
    omega
  let ev : W →ₗ[ℝ] ℝ := (LinearMap.proj i₀).comp W.subtype
  have hrange : Module.finrank ℝ ev.range ≤ 1 := by
    simpa using ev.range.finrank_le
  have hker : ev.ker ≠ ⊥ := by
    intro hh
    have hrank := ev.finrank_range_add_finrank_ker
    have hkzero : Module.finrank ℝ ev.ker = 0 := Submodule.finrank_eq_zero.mpr hh
    omega
  obtain ⟨q, hq, hq0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨q.val, ?_, ?_, ?_⟩
  · intro hh
    apply hq0
    exact Subtype.ext hh
  · exact LinearMap.mem_ker.mp hq
  · exact q.property

/-- Existence half of the manuscript's progress-set lemma. The proof
uses dimension and rank-nullity, without assuming an RREF algorithm. -/
theorem progressSet_exists
    (L : Submodule ℝ (I → ℝ)) {c : I → ℝ}
    (hc : ∀ i, 0 < c i)
    (hLc : ∀ a ∈ L, a ⬝ᵥ c = 0)
    (hdim : Module.finrank ℝ L + 2 ≤ Fintype.card I) :
    ∃ S : Set I, IsProgressSet L S := by
  classical
  have hcard : 0 < Fintype.card I := by omega
  let i₀ : I := Classical.choice (Fintype.card_pos_iff.mp hcard)
  obtain ⟨q, hq, hqzero, hLq⟩ := exists_null_witness_with_zero L i₀ hdim
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hq
  change q j ≠ 0 at hj
  by_cases hpos : 0 < q j
  · exact ⟨{i | 0 < q i}, progressSet_of_witness L hc hLc hLq
      ⟨j, hpos⟩ ⟨i₀, hqzero.le⟩⟩
  · have hneg : q j < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hj
    refine ⟨{i | 0 < -q i}, progressSet_of_witness L hc hLc ?_
      ⟨j, by linarith⟩ ⟨i₀, by simp [hqzero]⟩⟩
    intro a ha
    change a ⬝ᵥ (-q) = 0
    rw [dotProduct_neg, hLq a ha, neg_zero]

omit [Fintype I] [Fintype J] in
/-- Appending the new equation really yields one more independent
constraint, including when old classes split in the test round. -/
theorem augmented_constraints_linearIndependent
    {parent : J → I} (hp : Function.Surjective parent)
    {v : K → (I → ℝ)} (hv : LinearIndependent ℝ v)
    {S : Set I} (hS : IsProgressSet (Submodule.span ℝ (Set.range v)) S)
    {a : J → ℝ} (ha : a ≠ 0) (hcone : SignCone (parent ⁻¹' S) a) :
    LinearIndependent ℝ
      (fun o : Option K => o.casesOn' a (fun k => lift parent (v k))) := by
  apply (lift_linearIndependent hp hv).option
  have hh := new_constraint_not_mem_lifted hp
    (Submodule.span ℝ (Set.range v)) hS ha hcone
  rw [Submodule.map_span, ← Set.range_comp] at hh
  exact hh

omit [Fintype I] in
/-- Equal crossing-edge totals on the two sides imply that the signed
opposite-side counts are a valid equation for the refined class masses. -/
theorem signed_counts_constraint (parent : J → I) (S : Set I)
    [DecidablePred (· ∈ S)] (h c' : J → ℝ)
    (hbalance :
      (∑ j ∈ Finset.univ.filter (fun j => parent j ∈ S), h j * c' j) =
        ∑ j ∈ Finset.univ.filter (fun j => parent j ∉ S), h j * c' j) :
    (fun j => if parent j ∈ S then h j else -h j) ⬝ᵥ c' = 0 := by
  unfold dotProduct
  simp_rw [ite_mul, neg_mul]
  rw [Finset.sum_ite, Finset.sum_neg_distrib, hbalance]
  exact add_neg_cancel _

/-- The vertex-level signed opposite-side counts sum to zero in every
finite undirected weighted graph. Specialize weights to 0 or 1 for a
simple communication graph. -/
theorem signed_opposite_degrees_sum_zero (S : Set I)
    [DecidablePred (· ∈ S)] (w : I → I → ℝ)
    (hw : ∀ i j, w i j = w j i) :
    (∑ i, if i ∈ S then
      (∑ j ∈ Finset.univ.filter (fun j => j ∉ S), w i j)
      else -(∑ j ∈ Finset.univ.filter (fun j => j ∈ S), w i j)) = 0 := by
  rw [Finset.sum_ite, Finset.sum_neg_distrib]
  rw [cut_weight_double_count _ _ w hw]
  exact add_neg_cancel _

/-- Once opposite-side degree is constant on each refined class, the
signed class vector is orthogonal to the actual refined class sizes. -/
theorem refined_degree_constraint [DecidableEq I]
    (label : J → I) (S : Set I) [DecidablePred (· ∈ S)]
    (w : J → J → ℝ) (hw : ∀ u v, w u v = w v u)
    (h : I → ℝ)
    (huniform : ∀ v, h (label v) = if label v ∈ S then
      (∑ u ∈ Finset.univ.filter (fun u => label u ∉ S), w v u)
      else ∑ u ∈ Finset.univ.filter (fun u => label u ∈ S), w v u) :
    (fun i => if i ∈ S then h i else -h i) ⬝ᵥ
      parentMass label (fun _ => 1) = 0 := by
  classical
  rw [← lift_dot_parentMass]
  unfold dotProduct
  simp only [lift_apply, mul_one]
  calc
    _ = ∑ v, if label v ∈ S then
      (∑ u ∈ Finset.univ.filter (fun u => label u ∉ S), w v u)
      else -(∑ u ∈ Finset.univ.filter (fun u => label u ∈ S), w v u) := by
        apply Finset.sum_congr rfl
        intro v hv
        rw [huniform v]
        split_ifs <;> rfl
    _ = 0 := by simpa only [Set.mem_preimage] using
      signed_opposite_degrees_sum_zero (label ⁻¹' S) w hw

/-- At rank `m-1`, every solution of the homogeneous constraints is a
scalar multiple of the true nonzero class-size vector. -/
theorem nullspace_eq_line
    (L : Submodule ℝ (I → ℝ)) {c : I → ℝ} (hc : c ≠ 0)
    (hLc : ∀ a ∈ L, a ⬝ᵥ c = 0)
    (hdim : Module.finrank ℝ L + 1 = Fintype.card I)
    {y : I → ℝ} (hy : ∀ a ∈ L, a ⬝ᵥ y = 0) :
    ∃ t : ℝ, t • c = y := by
  let B : LinearMap.BilinForm ℝ (I → ℝ) := dotProductBilin ℝ ℝ
  let W := B.orthogonal L
  have hW : Module.finrank ℝ W = 1 := by
    have hh := LinearMap.BilinForm.finrank_orthogonal
      (B := B) dotProductBilin_nondegenerate L
    rw [Module.finrank_pi] at hh
    change Module.finrank ℝ W = _ at hh
    omega
  have hspan : (ℝ ∙ c) ≤ W := by
    apply Submodule.span_le.mpr
    intro x hx
    have hxc : x = c := Set.mem_singleton_iff.mp hx
    subst x
    exact hLc
  have heq : (ℝ ∙ c) = W := Submodule.eq_of_le_of_finrank_eq hspan
    (by rw [finrank_span_singleton hc, hW])
  apply Submodule.mem_span_singleton.mp
  rw [heq]
  exact hy

/-- A subspace of constraints orthogonal to a nonzero population vector
has dimension at most `m-1`. This is the invariant bounding iterations. -/
theorem constraint_dimension_bound
    (L : Submodule ℝ (I → ℝ)) {c : I → ℝ} (hc : c ≠ 0)
    (hLc : ∀ a ∈ L, a ⬝ᵥ c = 0) :
    Module.finrank ℝ L + 1 ≤ Fintype.card I := by
  let B : LinearMap.BilinForm ℝ (I → ℝ) := dotProductBilin ℝ ℝ
  let W := B.orthogonal L
  have hWne : W ≠ ⊥ := by
    intro hh
    have hcmem : c ∈ W := hLc
    rw [hh] at hcmem
    exact hc hcmem
  have hWdim : Module.finrank ℝ W ≠ 0 := by
    intro hh
    exact hWne (Submodule.finrank_eq_zero.mp hh)
  have hh := LinearMap.BilinForm.finrank_orthogonal
    (B := B) dotProductBilin_nondegenerate L
  rw [Module.finrank_pi] at hh
  change Module.finrank ℝ W = _ at hh
  omega

/-- The bound applies directly to any independent list of valid constraints. -/
theorem independent_constraints_card_bound [Fintype K]
    {v : K → (I → ℝ)} (hv : LinearIndependent ℝ v)
    {c : I → ℝ} (hc : c ≠ 0) (hvc : ∀ k, v k ⬝ᵥ c = 0) :
    Fintype.card K + 1 ≤ Fintype.card I := by
  let B : LinearMap.BilinForm ℝ (I → ℝ) := dotProductBilin ℝ ℝ
  have hspan : Submodule.span ℝ (Set.range v) ≤ (B.flip c).ker := by
    apply Submodule.span_le.mpr
    rintro a ⟨k, rfl⟩
    exact hvc k
  have hh := constraint_dimension_bound (Submodule.span ℝ (Set.range v)) hc
    (fun a ha => hspan ha)
  simpa only [finrank_span_eq_card hv] using hh

/-- The particular RREF witness used in the paper suffices: a selected
free coordinate is 1 and a second free coordinate is 0. -/
theorem progressSet_of_two_free_coordinates
    (L : Submodule ℝ (I → ℝ)) {c q : I → ℝ}
    (hc : ∀ i, 0 < c i) (hLc : ∀ a ∈ L, a ⬝ᵥ c = 0)
    (hLq : ∀ a ∈ L, a ⬝ᵥ q = 0) {f g : I}
    (hf : q f = 1) (hg : q g = 0) :
    IsProgressSet L {i | 0 < q i} := by
  exact progressSet_of_witness L hc hLc hLq
    ⟨f, by rw [hf]; norm_num⟩ ⟨g, hg.le⟩

/-- The rank condition and the normalization equation determine exactly
one solution: each class size divided by the total population. -/
theorem normalized_solution_unique
    (L : Submodule ℝ (I → ℝ)) {c : I → ℝ}
    (hc : (∑ i, c i) ≠ 0)
    (hLc : ∀ a ∈ L, a ⬝ᵥ c = 0)
    (hdim : Module.finrank ℝ L + 1 = Fintype.card I)
    {y : I → ℝ} (hy : ∀ a ∈ L, a ⬝ᵥ y = 0)
    (hsum : ∑ i, y i = 1) :
    y = fun i => c i / ∑ j, c j := by
  have hcne : c ≠ 0 := by
    intro hh
    apply hc
    simp [hh]
  obtain ⟨t, ht⟩ := nullspace_eq_line L hcne hLc hdim hy
  have htsum : t * ∑ i, c i = 1 := by
    rw [← ht] at hsum
    simpa only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] using hsum
  funext i
  have hi : y i = t * c i := by rw [← ht]; rfl
  rw [hi]
  apply (eq_div_iff hc).mpr
  calc
    (t * c i) * ∑ j, c j = (t * ∑ j, c j) * c i := by ring
    _ = c i := by rw [htsum, one_mul]

/-- Existence and uniqueness of the final normalized homogeneous system.
Together with refinement and rank growth this is the algebraic output
correctness of InputFrequency. -/
theorem existsUnique_normalized_solution
    (L : Submodule ℝ (I → ℝ)) {c : I → ℝ}
    (hc : (∑ i, c i) ≠ 0)
    (hLc : ∀ a ∈ L, a ⬝ᵥ c = 0)
    (hdim : Module.finrank ℝ L + 1 = Fintype.card I) :
    ∃! y : I → ℝ, (∀ a ∈ L, a ⬝ᵥ y = 0) ∧ ∑ i, y i = 1 := by
  refine ⟨(fun i => c i / ∑ j, c j), ⟨?_, ?_⟩, ?_⟩
  · intro a ha
    unfold dotProduct
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div]
    change (a ⬝ᵥ c) / (∑ j, c j) = 0
    rw [hLc a ha, zero_div]
  · rw [← Finset.sum_div, div_self hc]
  · intro y hy
    exact normalized_solution_unique L hc hLc hdim hy.1 hy.2

end OneBit.Algebra
