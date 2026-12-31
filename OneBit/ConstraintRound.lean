import OneBit.Flood
import OneBit.Algebra

/-!
# ConstraintRound: graph-to-linear-algebra correctness

This module composes the connected-graph argument with the algebraic
refinement argument. The graph, class labels, opposite-side counts, and
class sizes are actual finite objects. The new labels are assumed
surjective and opposite-side counts constant on each refined class.
The numerical compact-label assignment and distributed scheduling are
not implemented here.
-/

namespace OneBit.ConstraintRound

open scoped BigOperators
open OneBit.Algebra

variable {V I J K : Type*} [Fintype V] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]

/-- Unit weights on actual communication edges, zero elsewhere. -/
noncomputable def edgeWeight (G : SimpleGraph V) (u v : V) : ℝ := by
  classical
  exact if G.Adj u v then 1 else 0

omit [Fintype V] in
theorem edgeWeight_symmetric (G : SimpleGraph V) (u v : V) :
    edgeWeight G u v = edgeWeight G v u := by
  classical
  simp only [edgeWeight, G.adj_comm]

omit [Fintype V] in
theorem edgeWeight_nonneg (G : SimpleGraph V) (u v : V) :
    0 ≤ edgeWeight G u v := by
  classical
  unfold edgeWeight
  split_ifs <;> norm_num

/-- The number of neighbors on the other side, viewed as a real number. -/
noncomputable def oppositeDegree (G : SimpleGraph V) (T : Set V) (v : V) : ℝ := by
  classical
  exact if v ∈ T then ∑ u ∈ Finset.univ.filter (fun u => u ∉ T), edgeWeight G v u
    else ∑ u ∈ Finset.univ.filter (fun u => u ∈ T), edgeWeight G v u

theorem oppositeDegree_nonneg (G : SimpleGraph V) (T : Set V) (v : V) :
    0 ≤ oppositeDegree G T v := by
  classical
  unfold oppositeDegree
  split_ifs <;> exact Finset.sum_nonneg (fun u _ => edgeWeight_nonneg G v u)

/-- A proper, nonempty cut in a connected graph has a positive observed
opposite-side count, with no positivity assumption supplied by the caller. -/
theorem exists_positive_oppositeDegree (G : SimpleGraph V) (hG : G.Connected)
    (T : Set V) (hne : T.Nonempty) (hproper : T ≠ Set.univ) :
    ∃ v, 0 < oppositeDegree G T v := by
  classical
  let F : Finset V := Finset.univ.filter (fun v => v ∈ T)
  have hFne : F.Nonempty := by
    obtain ⟨v, hv⟩ := hne
    exact ⟨v, by simp [F, hv]⟩
  have hFproper : F ≠ Finset.univ := by
    intro h
    apply hproper
    ext v
    simp only [Set.mem_univ, iff_true]
    have hv : v ∈ F := by rw [h]; exact Finset.mem_univ v
    simpa [F] using hv
  obtain ⟨u, hu, v, hv, huv⟩ := Flood.exists_edge_across_cut G hG F hFne hFproper
  have huT : u ∈ T := by simpa [F] using hu
  have hvT : v ∉ T := by simpa [F] using hv
  refine ⟨u, ?_⟩
  simp only [oppositeDegree, if_pos huT]
  apply (Finset.sum_pos_iff_of_nonneg
    (fun w _ => edgeWeight_nonneg G u w)).mpr
  refine ⟨v, ?_, ?_⟩
  · simp [hvT]
  · simp [edgeWeight, huv]

/-- Actual refined class sizes, obtained by counting vertices in each fiber. -/
noncomputable def classSizes (label : V → J) : J → ℝ :=
  parentMass label (fun _ => 1)

omit [Fintype J] in
theorem classSizes_eq_card (label : V → J) (j : J) :
    classSizes label j = ((Finset.univ.filter (fun v => label v = j)).card : ℝ) := by
  simp [classSizes, parentMass]

omit [Fintype J] in
theorem classSizes_positive (label : V → J) (hlabel : Function.Surjective label)
    (j : J) : 0 < classSizes label j := by
  rw [classSizes_eq_card]
  apply Nat.cast_pos.mpr
  apply Finset.card_pos.mpr
  obtain ⟨v, hv⟩ := hlabel j
  exact ⟨v, by simp [hv]⟩

theorem classSizes_sum (label : V → J) :
    (∑ j, classSizes label j) = (Fintype.card V : ℝ) := by
  have hmass := lift_dot_parentMass label (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
  simpa [classSizes, dotProduct] using hmass.symm

/-- Actual old class sizes are sums of actual refined-child sizes. -/
theorem classSizes_parent (label : V → J) (parent : J → I) :
    classSizes (parent ∘ label) = parentMass parent (classSizes label) := by
  have hpair : ∀ a : I → ℝ,
      a ⬝ᵥ classSizes (parent ∘ label) = a ⬝ᵥ parentMass parent (classSizes label) := by
    intro a
    calc
      a ⬝ᵥ classSizes (parent ∘ label)
          = lift (parent ∘ label) a ⬝ᵥ (fun _ : V => 1) :=
        (lift_dot_parentMass (parent ∘ label) a (fun _ => 1)).symm
      _ = lift label (lift parent a) ⬝ᵥ (fun _ : V => 1) := rfl
      _ = lift parent a ⬝ᵥ classSizes label :=
        lift_dot_parentMass label (lift parent a) (fun _ => 1)
      _ = a ⬝ᵥ parentMass parent (classSizes label) :=
        lift_dot_parentMass parent a (classSizes label)
  funext i
  have hi := hpair (Pi.single i 1)
  simpa using hi

omit [Fintype V] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
/-- Parent and refined-label surjectivity transport nonempty proper old
class cuts to nonempty proper vertex cuts. -/
theorem vertex_cut_nonempty_proper (label : V → J) (parent : J → I)
    (hlabel : Function.Surjective label) (hparent : Function.Surjective parent)
    (S : Set I) (hne : S.Nonempty) (hproper : S ≠ Set.univ) :
    ((parent ∘ label) ⁻¹' S).Nonempty ∧ (parent ∘ label) ⁻¹' S ≠ Set.univ := by
  have hsurj := hparent.comp hlabel
  constructor
  · obtain ⟨i, hi⟩ := hne
    obtain ⟨v, hv⟩ := hsurj i
    refine ⟨v, ?_⟩
    change (parent ∘ label) v ∈ S
    rw [hv]
    exact hi
  · intro h
    apply hproper
    ext i
    simp only [Set.mem_univ, iff_true]
    obtain ⟨v, hv⟩ := hsurj i
    have hvin : v ∈ (parent ∘ label) ⁻¹' S := by rw [h]; trivial
    change (parent ∘ label) v ∈ S at hvin
    rwa [hv] at hvin

/-- The nonzero, valid new equation and validity/independence of the full
augmented list. This proves the graph-and-algebra content of part (3) of
`lem:bc-constraint-round-correct`, given the stated refinement invariants. -/
theorem constraint_round_correct (G : SimpleGraph V) (hG : G.Connected)
    (label : V → J) (parent : J → I)
    (hlabel : Function.Surjective label) (hparent : Function.Surjective parent)
    (rows : K → I → ℝ) (hind : LinearIndependent ℝ rows)
    (hvalid : ∀ k, rows k ⬝ᵥ classSizes (parent ∘ label) = 0)
    (S : Set I) [DecidablePred (· ∈ S)]
    (hS : IsProgressSet (Submodule.span ℝ (Set.range rows)) S)
    (h : J → ℝ)
    (huniform : ∀ v, h (label v) = oppositeDegree G ((parent ∘ label) ⁻¹' S) v) :
    let a : J → ℝ := fun j => if parent j ∈ S then h j else -h j
    a ≠ 0 ∧ a ⬝ᵥ classSizes label = 0 ∧
      (∀ k, lift parent (rows k) ⬝ᵥ classSizes label = 0) ∧
      LinearIndependent ℝ
        (fun o : Option K => o.casesOn' a (fun k => lift parent (rows k))) := by
  classical
  dsimp only
  have hcut := vertex_cut_nonempty_proper label parent hlabel hparent S hS.1 hS.2.1
  obtain ⟨v, hv⟩ := exists_positive_oppositeDegree G hG _ hcut.1 hcut.2
  have hpositive : ∃ j, 0 < h j := ⟨label v, by rw [huniform v]; exact hv⟩
  have hnonneg : ∀ j, 0 ≤ h j := by
    intro j
    obtain ⟨v, rfl⟩ := hlabel j
    rw [huniform v]
    exact oppositeDegree_nonneg G _ v
  have hne := signed_counts_ne_zero parent S h hpositive
  have hcone := signed_counts_in_cone parent S h hnonneg
  refine ⟨hne, ?_, ?_, augmented_constraints_linearIndependent hparent hind hS hne hcone⟩
  · have hu : ∀ v, h (label v) = if label v ∈ parent ⁻¹' S then
        (∑ u ∈ Finset.univ.filter (fun u => label u ∉ parent ⁻¹' S), edgeWeight G v u)
        else ∑ u ∈ Finset.univ.filter (fun u => label u ∈ parent ⁻¹' S), edgeWeight G v u := by
      intro v
      simpa only [oppositeDegree, Set.mem_preimage, Function.comp_apply] using huniform v
    simpa only [Set.mem_preimage, classSizes] using
      refined_degree_constraint label (parent ⁻¹' S) (edgeWeight G)
        (edgeWeight_symmetric G) h hu
  · intro k
    exact lift_preserves_constraint parent (classSizes_parent label parent) (hvalid k)

end OneBit.ConstraintRound
