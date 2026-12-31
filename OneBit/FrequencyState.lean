import OneBit.Frequency
import OneBit.ConstraintRound
import OneBit.Refinement

/-!
# Executable common data and invariants of InputFrequency

The data contains rational ordered constraints, compact labels, and the
original input attached to each current class. Proofs are separate from the
data and are not extra information available to agents.
-/
namespace OneBit.FrequencyState

open scoped BigOperators

variable {V : Type*} [Fintype V]

structure Config (V : Type*) where
  m : ℕ
  r : ℕ
  label : V → Fin m
  origin : Fin m → ℕ
  rows : Fin r → Fin m → ℚ

/-- Store rational input rows in finite arrays, so later coefficient reads
do not replay a chain of earlier refinement functions. -/
def materializeRows {m r : ℕ} (rows : Fin r → Fin m → ℚ) : Fin r → Fin m → ℚ :=
  let data := Vector.ofFn (fun k => Vector.ofFn (rows k))
  fun k j => (data.get k).get j

@[simp] theorem materializeRows_eq {m r : ℕ} (rows : Fin r → Fin m → ℚ) :
    materializeRows rows = rows := by
  funext k j
  simp [materializeRows]

def realRows (s : Config V) (i : Fin s.r) (j : Fin s.m) : ℝ := s.rows i j

def masses (s : Config V) : Fin s.m → ℝ := Frequency.classMass s.label

structure Valid (input : V → ℕ) (s : Config V) : Prop where
  compact : Function.Surjective s.label
  origins : ∀ v, s.origin (s.label v) = input v
  independent : LinearIndependent ℝ (realRows s)
  constraints : ∀ i, realRows s i ⬝ᵥ masses s = 0

def initialLabel (I : Finset ℕ) (x : ℕ) (hx : x ∈ I) : Fin I.card :=
  (I.orderIsoOfFin rfl).symm ⟨x, hx⟩

def initialOrigin (I : Finset ℕ) (i : Fin I.card) : ℕ :=
  (I.orderIsoOfFin rfl i).val

@[simp] theorem initialOrigin_label (I : Finset ℕ) (x : ℕ) (hx : x ∈ I) :
    initialOrigin I (initialLabel I x hx) = x := by
  exact congrArg Subtype.val ((I.orderIsoOfFin rfl).apply_symm_apply ⟨x, hx⟩)

/-- Initialization is local once DistinctValues has returned its common set. -/
def initialConfig (input : V → ℕ) (I : Finset ℕ) (hmem : ∀ v, input v ∈ I) : Config V where
  m := I.card
  r := 0
  label v := initialLabel I (input v) (hmem v)
  origin := initialOrigin I
  rows := Fin.elim0

theorem initialConfig_valid (input : V → ℕ) (I : Finset ℕ)
    (hmem : ∀ v, input v ∈ I) (hused : ∀ x ∈ I, ∃ v, input v = x) :
    Valid input (initialConfig input I hmem) := by
  constructor
  · intro i
    obtain ⟨v, hv⟩ := hused (initialOrigin I i) (I.orderIsoOfFin rfl i).property
    refine ⟨v, ?_⟩
    apply (I.orderIsoOfFin rfl).injective
    apply Subtype.ext
    simpa [initialConfig, initialLabel, initialOrigin] using hv
  · intro v
    exact initialOrigin_label I (input v) (hmem v)
  · change LinearIndependent ℝ (fun i : Fin 0 => realRows (initialConfig input I hmem) i)
    exact linearIndependent_empty_type
  · intro i; exact Fin.elim0 i

theorem classes_le_population (input : V → ℕ) (s : Config V) (hs : Valid input s) :
    s.m ≤ Fintype.card V := by
  simpa using Fintype.card_le_of_surjective s.label hs.compact

theorem masses_positive (input : V → ℕ) (s : Config V) (hs : Valid input s)
    (i : Fin s.m) : 0 < masses s i := by
  exact ConstraintRound.classSizes_positive s.label hs.compact i

omit [Fintype V] in
theorem classes_positive [Nonempty V] (s : Config V) : 0 < s.m := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact Nat.zero_lt_of_lt (s.label v).isLt

theorem constraint_count_lt [Nonempty V] (input : V → ℕ)
    (s : Config V) (hs : Valid input s) : s.r < s.m := by
  apply Refinement.constraint_count_lt_classes (realRows s) (masses s) ?_
    hs.independent hs.constraints
  intro hzero
  obtain ⟨v⟩ := ‹Nonempty V›
  have hp := masses_positive input s hs (s.label v)
  rw [hzero] at hp
  exact (lt_irrefl (0 : ℝ)) hp

theorem span_constraints (input : V → ℕ) (s : Config V) (hs : Valid input s)
    (a : Fin s.m → ℝ) (ha : a ∈ Submodule.span ℝ (Set.range (realRows s))) :
    a ⬝ᵥ masses s = 0 := by
  have hspan : Submodule.span ℝ (Set.range (realRows s)) ≤
      LinearMap.ker (Refinement.dotFunctional (masses s)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hs.constraints i
  exact hspan ha

def signedRow {m m' : ℕ} (parent : Fin m' → Fin m)
    (counts : Fin m' → ℕ) (S : Finset (Fin m)) (j : Fin m') : ℚ :=
  if parent j ∈ S then counts j else -(counts j : ℚ)

/-- The exact local data update: copy old coefficients in their original
order, append the signed equation, and inherit each child's original input. -/
def refine (s : Config V) (m' : ℕ) (newLabel : V → Fin m')
    (parent : Fin m' → Fin s.m) (counts : Fin m' → ℕ) (S : Finset (Fin s.m)) :
    Config V where
  m := m'
  r := s.r + 1
  label := newLabel
  origin j := s.origin (parent j)
  rows := materializeRows (Fin.snoc (fun i j => s.rows i (parent j)) (signedRow parent counts S))

omit [Fintype V] in
theorem realRows_refine (s : Config V) (m' : ℕ) (newLabel : V → Fin m')
    (parent : Fin m' → Fin s.m) (counts : Fin m' → ℕ) (S : Finset (Fin s.m)) :
    realRows (refine s m' newLabel parent counts S) =
      Fin.snoc (fun i => Algebra.lift parent (realRows s i))
        (fun j => if parent j ∈ S then (counts j : ℝ) else -(counts j : ℝ)) := by
  funext i j
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp only [realRows, refine, materializeRows_eq, Fin.snoc_last, signedRow]
    split_ifs <;> norm_cast
  · simp [realRows, refine, Algebra.lift]

theorem refine_valid (input : V → ℕ) (s : Config V) (hs : Valid input s)
    (m' : ℕ) (newLabel : V → Fin m') (hlabel : Function.Surjective newLabel)
    (parent : Fin m' → Fin s.m) (hparent : ∀ v, parent (newLabel v) = s.label v)
    (counts : Fin m' → ℕ) (S : Finset (Fin s.m))
    (hS : Algebra.IsProgressSet (Submodule.span ℝ (Set.range (realRows s))) (↑S))
    (G : SimpleGraph V) (hG : G.Connected)
    (hcounts : ∀ v, (counts (newLabel v) : ℝ) =
      ConstraintRound.oppositeDegree G (s.label ⁻¹' (↑S : Set (Fin s.m))) v) :
    Valid input (refine s m' newLabel parent counts S) := by
  have hp : Function.Surjective parent := by
    intro i
    obtain ⟨v, hv⟩ := hs.compact i
    exact ⟨newLabel v, (hparent v).trans hv⟩
  have hcomp : parent ∘ newLabel = s.label := funext hparent
  have halg := ConstraintRound.constraint_round_correct G hG newLabel parent hlabel hp
    (realRows s) hs.independent (by intro i; rw [hcomp]; exact hs.constraints i) (↑S) hS
    (fun j => (counts j : ℝ)) (by simpa only [hcomp] using hcounts)
  dsimp only at halg
  constructor
  · exact hlabel
  · intro v
    change s.origin (parent (newLabel v)) = input v
    rw [hparent, hs.origins]
  · rw [realRows_refine]
    exact linearIndependent_finSnoc.mpr (linearIndependent_option.mp halg.2.2.2)
  · intro i
    rw [realRows_refine]
    change (Fin.snoc (fun k : Fin s.r => Algebra.lift parent (realRows s k))
      (fun j : Fin m' => if parent j ∈ S then (counts j : ℝ) else -(counts j : ℝ)) :
      Fin (s.r + 1) → Fin m' → ℝ) i ⬝ᵥ
        ConstraintRound.classSizes newLabel = 0
    refine Fin.lastCases ?_ (fun k => ?_) i
    · rw [Fin.snoc_last]; exact halg.2.1
    · rw [Fin.snoc_castSucc]; exact halg.2.2.1 k

end OneBit.FrequencyState
