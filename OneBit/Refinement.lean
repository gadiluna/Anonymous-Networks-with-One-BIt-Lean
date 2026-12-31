import Mathlib

/-!
# Finite partition refinement and cumulative cost

The total-refinement lemma is proved for actual finite image partitions:
`label t v` is the class label of vertex `v`, and every old label is a
function of its new label. Independent constraints annihilating a nonzero
class-size vector are proved to have rank strictly below the class count.
The execution theorems explicitly state the invariants they consume; they
do not claim to verify the full ConstraintRound program.
-/

namespace OneBit.Refinement

variable {V L : Type*} [Fintype V] [DecidableEq L]

/-- The number of nonempty classes induced by local labels. -/
def classCount (label : V → L) : ℕ := (Finset.univ.image label).card

theorem classCount_le_population (label : V → L) :
    classCount label ≤ Fintype.card V := by
  exact (Finset.card_image_le).trans_eq Finset.card_univ

/-- If an old class is recoverable from its new label, refinement never
merges old classes. Labels need not be compact for this theorem. -/
theorem classCount_mono_of_parent (old new : V → L) (parent : L → L)
    (hparent : ∀ v, parent (new v) = old v) :
    classCount old ≤ classCount new := by
  have himage : Finset.univ.image old = (Finset.univ.image new).image parent := by
    rw [Finset.image_image]
    congr 1
    funext v
    exact (hparent v).symm
  unfold classCount
  rw [himage]
  exact Finset.card_image_le

/-- Exact finite telescoping, without subtraction under the sum. -/
theorem cumulative_increments (m fresh : ℕ → ℕ) (t : ℕ)
    (hstep : ∀ i < t, m (i + 1) = m i + fresh i) :
    m 0 + ∑ i ∈ Finset.range t, fresh i = m t := by
  induction t with
  | zero => simp
  | succ t ih =>
      have hpast : ∀ i < t, m (i + 1) = m i + fresh i :=
        fun i hi => hstep i (by omega)
      rw [Finset.sum_range_succ, ← Nat.add_assoc, ih hpast, hstep t (by omega)]

/-- Lemma `lem:bc-total-refinements`, from exact class-count updates. -/
theorem total_fresh_le (m fresh : ℕ → ℕ) (n q t : ℕ)
    (hstart : m 0 = q)
    (hstep : ∀ i < t, m (i + 1) = m i + fresh i)
    (hbound : m t ≤ n) :
    ∑ i ∈ Finset.range t, fresh i ≤ n - q := by
  have htel := cumulative_increments m fresh t hstep
  rw [hstart] at htel
  omega

/-- Fresh nonempty classes counted directly from a finite partition trace. -/
def freshClasses (label : ℕ → V → L) (i : ℕ) : ℕ :=
  classCount (label (i + 1)) - classCount (label i)

/-- The manuscript's total-refinement bound for actual partitions. The
only structural assumption is the parent relation at every executed step. -/
theorem total_partition_refinements (label : ℕ → V → L) (parent : ℕ → L → L)
    (t : ℕ) (hparent : ∀ i < t, ∀ v, parent i (label (i + 1) v) = label i v) :
    ∑ i ∈ Finset.range t, freshClasses label i ≤
      Fintype.card V - classCount (label 0) := by
  apply total_fresh_le (fun i => classCount (label i)) (freshClasses label)
      (Fintype.card V) (classCount (label 0)) t rfl
  · intro i hi
    have hmono := classCount_mono_of_parent (label i) (label (i + 1)) (parent i)
      (hparent i hi)
    unfold freshClasses
    omega
  · exact classCount_le_population (label t)

/-- A finite independent family annihilated by a nonzero linear functional
cannot fill the entire ambient space. -/
theorem independent_annihilated_card_lt {K : Type*} [Field K] {r m : ℕ}
    (f : (Fin m → K) →ₗ[K] K) (hf : f ≠ 0)
    (A : Fin r → Fin m → K) (hA : LinearIndependent K A)
    (hzero : ∀ i, f (A i) = 0) : r < m := by
  have hspan : Submodule.span K (Set.range A) ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hzero i
  have hproper : Submodule.span K (Set.range A) ≠ ⊤ := by
    intro htop
    rw [htop] at hspan
    exact hf (LinearMap.ker_eq_top.mp (top_le_iff.mp hspan))
  have hdim := Submodule.finrank_lt hproper
  simpa [finrank_span_eq_card hA, Module.finrank_pi] using hdim

/-- The linear functional defining the class-size hyperplane. -/
noncomputable def dotFunctional {m : ℕ} (c : Fin m → ℝ) :
    (Fin m → ℝ) →ₗ[ℝ] ℝ where
  toFun a := dotProduct a c
  map_add' a b := add_dotProduct a b c
  map_smul' t a := by simp [smul_dotProduct]

/-- The actual linear-algebraic rank bound used by InputFrequency: a list
of independent constraints for a nonzero class-size vector has at most
`m - 1` members. Positivity implies nonzeroness in every nonempty network. -/
theorem constraint_count_lt_classes {r m : ℕ}
    (A : Fin r → Fin m → ℝ) (c : Fin m → ℝ) (hc : c ≠ 0)
    (hA : LinearIndependent ℝ A) (hzero : ∀ i, dotProduct (A i) c = 0) : r < m := by
  apply independent_annihilated_card_lt (dotFunctional c) ?_ A hA hzero
  intro hf
  have hself : dotProduct c c = 0 := by
    change dotFunctional c c = 0
    rw [hf]
    rfl
  exact hc (dotProduct_self_eq_zero.mp hself)

/-- One new independent constraint per iteration makes the rank equal
the number of completed iterations, provided the initial list is empty. -/
theorem rank_eq_iterations (rank : ℕ → ℕ) (t : ℕ) (hzero : rank 0 = 0)
    (hstep : ∀ i < t, rank (i + 1) = rank i + 1) : rank t = t := by
  induction t with
  | zero => exact hzero
  | succ t ih =>
      rw [hstep t (by omega), ih (fun i hi => hstep i (by omega))]

/-- The iteration bound used in the InputFrequency proof. The strict rank
bound is an explicit input here; this theorem is the integer deduction
from that linear-algebraic invariant. -/
theorem iterations_le_population_sub_one (rank : ℕ → ℕ) (t m n : ℕ)
    (hzero : rank 0 = 0)
    (hstep : ∀ i < t, rank (i + 1) = rank i + 1)
    (hrank : rank t < m) (hclasses : m ≤ n) : t ≤ n - 1 := by
  have hr := rank_eq_iterations rank t hzero hstep
  omega

/-- Exact quantitative version of the aggregate `O(U n² log n)` deduction.
`ell` is the chosen logarithmic factor and `C` the constant in the
per-invocation estimate. All per-invocation cost assumptions are explicit. -/
theorem aggregate_round_bound (rounds m fresh : ℕ → ℕ) (C U ell n t : ℕ)
    (ht : t ≤ n - 1)
    (hclasses : ∀ i < t, m i + fresh i ≤ n)
    (hcost : ∀ i < t, rounds i ≤ C * U * (m i + fresh i) * ell) :
    ∑ i ∈ Finset.range t, rounds i ≤ C * U * n * (n - 1) * ell := by
  calc
    ∑ i ∈ Finset.range t, rounds i ≤
        ∑ i ∈ Finset.range t, C * U * n * ell := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      exact (hcost i hi').trans
        (Nat.mul_le_mul_right ell (Nat.mul_le_mul_left (C * U) (hclasses i hi')))
    _ = t * (C * U * n * ell) := by simp [Nat.mul_comm]
    _ ≤ (n - 1) * (C * U * n * ell) := Nat.mul_le_mul_right _ ht
    _ = C * U * n * (n - 1) * ell := by ring

end OneBit.Refinement
