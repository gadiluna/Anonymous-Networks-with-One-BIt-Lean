import OneBit.ConstraintRound
import OneBit.DistinctValues

/-!
Deterministic compact labels for ConstraintRound. Each old class keeps its
label at its least observed count; all remaining pairs receive consecutive
labels in increasing (old label, count) order.
-/
namespace OneBit.CompactRefinement

open scoped BigOperators

structure Table (m : ℕ) where
  counts : Fin m → Finset ℕ
  nonempty : ∀ x, (counts x).Nonempty

@[ext] theorem Table.ext {m : ℕ} {C D : Table m} (h : C.counts = D.counts) : C = D := by
  cases C
  cases D
  cases h
  rfl

namespace Table

variable {m : ℕ}

def minimum (C : Table m) (x : Fin m) : ℕ := (C.counts x).min' (C.nonempty x)

theorem minimum_mem (C : Table m) (x : Fin m) : C.minimum x ∈ C.counts x :=
  Finset.min'_mem _ _

def extras (C : Table m) : Finset (Fin m ×ₗ ℕ) :=
  Finset.univ.biUnion (fun x => ((C.counts x).erase (C.minimum x)).image
    (fun h => toLex (x, h)))

@[simp] theorem mem_extras (C : Table m) (x : Fin m) (h : ℕ) :
    toLex (x,h) ∈ C.extras ↔ h ∈ C.counts x ∧ h ≠ C.minimum x := by
  simp only [extras, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image, Finset.mem_erase, Prod.mk.injEq, toLex_inj]
  constructor
  · rintro ⟨y, k, ⟨hne, hk⟩, heq⟩
    cases heq.1
    cases heq.2
    exact ⟨hk, hne⟩
  · rintro ⟨hh, hne⟩
    exact ⟨x, h, ⟨hne, hh⟩, rfl, rfl⟩

def size (C : Table m) : ℕ := m + C.extras.card

def extraEquiv (C : Table m) : Fin C.extras.card ≃ ↥C.extras :=
  (C.extras.orderIsoOfFin rfl).toEquiv

def split (C : Table m) : Fin C.size ≃ (Fin m ⊕ ↥C.extras) :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) C.extraEquiv)

def parent (C : Table m) (j : Fin C.size) : Fin m :=
  match C.split j with
  | .inl x => x
  | .inr p => (ofLex p.val).1

def count (C : Table m) (j : Fin C.size) : ℕ :=
  match C.split j with
  | .inl x => C.minimum x
  | .inr p => (ofLex p.val).2

def label (C : Table m) (x : Fin m) (h : ℕ) (hh : h ∈ C.counts x) : Fin C.size :=
  C.split.symm (if heq : h = C.minimum x then .inl x
    else .inr ⟨toLex (x,h), (C.mem_extras x h).mpr ⟨hh, heq⟩⟩)

theorem label_value_congr {C D : Table m} (hCD : C = D) (x : Fin m) (h : ℕ)
    (hc : h ∈ C.counts x) (hd : h ∈ D.counts x) :
    (C.label x h hc).val = (D.label x h hd).val := by
  cases hCD
  rfl

@[simp] theorem parent_label (C : Table m) (x : Fin m) (h : ℕ)
    (hh : h ∈ C.counts x) : C.parent (C.label x h hh) = x := by
  simp only [parent, label, Equiv.apply_symm_apply]
  split_ifs <;> rfl

@[simp] theorem count_label (C : Table m) (x : Fin m) (h : ℕ)
    (hh : h ∈ C.counts x) : C.count (C.label x h hh) = h := by
  simp only [count, label, Equiv.apply_symm_apply]
  split_ifs with heq
  · exact heq.symm
  · rfl

theorem count_mem (C : Table m) (j : Fin C.size) :
    C.count j ∈ C.counts (C.parent j) := by
  unfold count parent
  split
  · exact C.minimum_mem _
  · rename_i p hp
    exact ((C.mem_extras _ _).mp p.property).1

@[simp] theorem label_parent_count (C : Table m) (j : Fin C.size) :
    C.label (C.parent j) (C.count j) (C.count_mem j) = j := by
  apply C.split.injective
  simp only [label, Equiv.apply_symm_apply]
  generalize hj : C.split j = p
  cases p with
  | inl x => simp [parent, count, hj]
  | inr p =>
    have hp := ((C.mem_extras _ _).mp p.property).2
    change (ofLex p.val).2 ≠ C.minimum (ofLex p.val).1 at hp
    simp only [parent, count, hj, hp, dite_false, Sum.inr.injEq]
    apply Subtype.ext
    rfl

theorem label_eq_iff (C : Table m) (x y : Fin m) (h k : ℕ)
    (hh : h ∈ C.counts x) (hk : k ∈ C.counts y) :
    C.label x h hh = C.label y k hk ↔ x = y ∧ h = k := by
  constructor
  · intro he
    exact ⟨by simpa using congrArg C.parent he, by simpa using congrArg C.count he⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem parent_surjective (C : Table m) : Function.Surjective C.parent := by
  intro x
  exact ⟨C.label x (C.minimum x) (C.minimum_mem x), C.parent_label _ _ _⟩

theorem minimum_retains_label (C : Table m) (x : Fin m) :
    C.label x (C.minimum x) (C.minimum_mem x) = Fin.castAdd C.extras.card x := by
  simp only [label, dite_true]
  rfl

theorem fresh_label_value (C : Table m) (x : Fin m) (h : ℕ)
    (hh : h ∈ C.counts x) (hne : h ≠ C.minimum x) :
    (C.label x h hh).val = m +
      ((C.extras.orderIsoOfFin rfl).symm
        ⟨toLex (x,h), (C.mem_extras x h).mpr ⟨hh, hne⟩⟩).val := by
  simp only [label, dif_neg hne]
  rfl

/-- Fresh labels follow the literal old-class/count lexicographic order. -/
theorem fresh_label_lt_iff (C : Table m) (x y : Fin m) (h k : ℕ)
    (hh : h ∈ C.counts x) (hk : k ∈ C.counts y)
    (hne : h ≠ C.minimum x) (kne : k ≠ C.minimum y) :
    (C.label x h hh).val < (C.label y k hk).val ↔ x < y ∨ x = y ∧ h < k := by
  rw [C.fresh_label_value x h hh hne, C.fresh_label_value y k hk kne,
    Nat.add_lt_add_iff_left]
  change ((C.extras.orderIsoOfFin rfl).symm
      ⟨toLex (x,h), (C.mem_extras x h).mpr ⟨hh, hne⟩⟩) <
    ((C.extras.orderIsoOfFin rfl).symm
      ⟨toLex (y,k), (C.mem_extras y k).mpr ⟨hk, kne⟩⟩) ↔ _
  rw [OrderIso.lt_iff_lt]
  exact Prod.Lex.toLex_lt_toLex

theorem card_extras (C : Table m) :
    C.extras.card = ∑ x, ((C.counts x).card - 1) := by
  rw [extras, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro x _
    rw [Finset.card_image_of_injective]
    · exact Finset.card_erase_of_mem (C.minimum_mem x)
    · intro a b h
      exact congrArg (fun p => (ofLex p).2) h
  · intro x _ y _ hxy
    apply Finset.disjoint_left.mpr
    intro p hx hy
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hx
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hy
    apply hxy
    exact congrArg (fun p => (ofLex p).1) (ha.trans hb.symm)

theorem size_eq_sum_card (C : Table m) : C.size = ∑ x, (C.counts x).card := by
  have hpos : ∀ x, 1 ≤ (C.counts x).card := fun x =>
    Finset.card_pos.mpr (C.nonempty x)
  have hsum : (∑ x : Fin m, ((C.counts x).card - 1)) + m =
      ∑ x, (C.counts x).card := by
    calc
      _ = ∑ x : Fin m, (((C.counts x).card - 1) + 1) := by
        rw [Finset.sum_add_distrib]; simp
      _ = _ := Finset.sum_congr rfl (fun x _ => Nat.sub_add_cancel (hpos x))
  simpa [size, card_extras, Nat.add_comm] using hsum

theorem old_size_le (C : Table m) : m ≤ C.size := Nat.le_add_right _ _

/-- The ordered rational constraint list is lifted in place and the signed
observed-count row is appended at the end. -/
def orderedRows {r : ℕ} (C : Table m) (rows : Fin r → Fin m → ℚ)
    (S : Finset (Fin m)) : Fin (r + 1) → Fin C.size → ℚ :=
  Fin.snoc (fun i j => rows i (C.parent j))
    (fun j => if C.parent j ∈ S then (C.count j : ℚ) else -(C.count j : ℚ))

@[simp] theorem orderedRows_old {r : ℕ} (C : Table m) (rows : Fin r → Fin m → ℚ)
    (S : Finset (Fin m)) (i : Fin r) (j : Fin C.size) :
    C.orderedRows rows S i.castSucc j = rows i (C.parent j) := by
  simp [orderedRows]

@[simp] theorem orderedRows_new {r : ℕ} (C : Table m) (rows : Fin r → Fin m → ℚ)
    (S : Finset (Fin m)) (j : Fin C.size) :
    C.orderedRows rows S (Fin.last r) j =
      if C.parent j ∈ S then (C.count j : ℚ) else -(C.count j : ℚ) := by
  simp [orderedRows]

end Table

section Observations

variable {V : Type*} [Fintype V] {m : ℕ}

def observedCounts (old : V → Fin m) (obs : V → ℕ) (x : Fin m) : Finset ℕ :=
  (Finset.univ.filter (fun v => old v = x)).image obs

@[simp] theorem mem_observedCounts (old : V → Fin m) (obs : V → ℕ)
    (x : Fin m) (h : ℕ) : h ∈ observedCounts old obs x ↔ ∃ v, old v = x ∧ obs v = h := by
  simp [observedCounts]

def fromObservations (old : V → Fin m) (obs : V → ℕ)
    (hsurj : Function.Surjective old) : Table m where
  counts := observedCounts old obs
  nonempty x := by
    obtain ⟨v, hv⟩ := hsurj x
    exact ⟨obs v, (mem_observedCounts old obs x _).mpr ⟨v, hv, rfl⟩⟩

def refinedLabel (old : V → Fin m) (obs : V → ℕ)
    (hsurj : Function.Surjective old) (v : V) :
    Fin (fromObservations old obs hsurj).size :=
  (fromObservations old obs hsurj).label (old v) (obs v)
    ((mem_observedCounts old obs _ _).mpr ⟨v, rfl, rfl⟩)

@[simp] theorem parent_refinedLabel (old : V → Fin m) (obs : V → ℕ)
    (hsurj : Function.Surjective old) (v : V) :
    (fromObservations old obs hsurj).parent (refinedLabel old obs hsurj v) = old v := by
  exact Table.parent_label _ _ _ _

@[simp] theorem count_refinedLabel (old : V → Fin m) (obs : V → ℕ)
    (hsurj : Function.Surjective old) (v : V) :
    (fromObservations old obs hsurj).count (refinedLabel old obs hsurj v) = obs v := by
  exact Table.count_label _ _ _ _

theorem refinedLabel_eq_iff (old : V → Fin m) (obs : V → ℕ)
    (hsurj : Function.Surjective old) (u v : V) :
    refinedLabel old obs hsurj u = refinedLabel old obs hsurj v ↔
      old u = old v ∧ obs u = obs v := Table.label_eq_iff _ _ _ _ _ _ _

theorem refinedLabel_surjective (old : V → Fin m) (obs : V → ℕ)
    (hsurj : Function.Surjective old) :
    Function.Surjective (refinedLabel old obs hsurj) := by
  intro j
  let C := fromObservations old obs hsurj
  have hj := C.count_mem j
  obtain ⟨v, hv, hh⟩ := (mem_observedCounts old obs _ _).mp hj
  refine ⟨v, ?_⟩
  change C.label (old v) (obs v) _ = j
  simpa only [hv, hh] using C.label_parent_count j

theorem refined_size_le_population (old : V → Fin m) (obs : V → ℕ)
    (hsurj : Function.Surjective old) :
    (fromObservations old obs hsurj).size ≤ Fintype.card V := by
  simpa using Fintype.card_le_of_surjective (refinedLabel old obs hsurj)
    (refinedLabel_surjective old obs hsurj)

end Observations

section EncodedCalls

variable {V : Type*} [Fintype V] {m : ℕ}

/-- The actual positive integer supplied by each agent to call `x`. -/
def callInput (old : V → Fin m) (obs : V → ℕ) (x : Fin m) (v : V) : ℕ :=
  if old v = x then obs v + 2 else 1

omit [Fintype V] in
theorem callInput_positive (old : V → Fin m) (obs : V → ℕ) (x : Fin m) (v : V) :
    1 ≤ callInput old obs x v := by
  unfold callInput
  split_ifs <;> omega

def callValues (old : V → Fin m) (obs : V → ℕ) (x : Fin m) : Finset ℕ :=
  Finset.univ.image (callInput old obs x)

/-- Removing the sentinel recovers exactly the encoded class counts. -/
theorem callValues_erase (old : V → Fin m) (obs : V → ℕ) (x : Fin m) :
    (callValues old obs x).erase 1 =
      (observedCounts old obs x).image (fun h => h + 2) := by
  ext z
  simp only [Finset.mem_erase, callValues, Finset.mem_image, Finset.mem_univ,
    true_and, mem_observedCounts]
  constructor
  · rintro ⟨hne, v, hv⟩
    have hclass : old v = x := by
      by_contra hc
      simp [callInput, hc] at hv
      omega
    exact ⟨obs v, ⟨v, hclass, rfl⟩, by simpa [callInput, hclass] using hv⟩
  · rintro ⟨h, ⟨v, hv, hh⟩, rfl⟩
    exact ⟨by omega, v, by simp [callInput, hv, hh]⟩

theorem decode_callValues (old : V → Fin m) (obs : V → ℕ) (x : Fin m) :
    ((callValues old obs x).erase 1).image (fun z => z - 2) =
      observedCounts old obs x := by
  rw [callValues_erase, Finset.image_image]
  convert (Finset.image_id (s := observedCounts old obs x)) using 1
  ext h
  simp

/-- The local data construction uses only the returned finite sets. -/
def decodedCounts {m : ℕ} (returned : Fin m → Finset ℕ) (x : Fin m) : Finset ℕ :=
  ((returned x).erase 1).image (fun z => z - 2)

theorem decodedCounts_eq (old : V → Fin m) (obs : V → ℕ)
    (returned : Fin m → Finset ℕ)
    (hreturned : ∀ x, returned x = callValues old obs x) :
    decodedCounts returned = observedCounts old obs := by
  funext x
  simp only [decodedCounts, hreturned, decode_callValues]

def localTable (old : V → Fin m) (obs : V → ℕ) (hsurj : Function.Surjective old)
    (returned : Fin m → Finset ℕ)
    (hreturned : ∀ x, returned x = callValues old obs x) : Table m where
  counts := decodedCounts returned
  nonempty x := by
    rw [decodedCounts_eq old obs returned hreturned]
    exact (fromObservations old obs hsurj).nonempty x

theorem localTable_eq (old : V → Fin m) (obs : V → ℕ) (hsurj : Function.Surjective old)
    (returned : Fin m → Finset ℕ)
    (hreturned : ∀ x, returned x = callValues old obs x) :
    localTable old obs hsurj returned hreturned = fromObservations old obs hsurj := by
  apply Table.ext
  exact decodedCounts_eq old obs returned hreturned

/-- Each agent's new label is computed from its own old label and count,
using only the count sets returned to that agent. -/
def localLabel (old : V → Fin m) (obs : V → ℕ) (hsurj : Function.Surjective old)
    (returned : Fin m → Finset ℕ)
    (hreturned : ∀ x, returned x = callValues old obs x) (v : V) :
    Fin (localTable old obs hsurj returned hreturned).size :=
  (localTable old obs hsurj returned hreturned).label (old v) (obs v) (by
    change obs v ∈ decodedCounts returned (old v)
    rw [decodedCounts_eq old obs returned hreturned]
    exact (mem_observedCounts old obs _ _).mpr ⟨v, rfl, rfl⟩)

theorem localLabel_value (old : V → Fin m) (obs : V → ℕ)
    (hsurj : Function.Surjective old) (returned : Fin m → Finset ℕ)
    (hreturned : ∀ x, returned x = callValues old obs x) (v : V) :
    (localLabel old obs hsurj returned hreturned v).val =
      (refinedLabel old obs hsurj v).val := by
  exact Table.label_value_congr (localTable_eq old obs hsurj returned hreturned)
    _ _ _ _

/-- Every agent constructs literally identical compact-label data from its
own DistinctValues results. No choices depend on an agent identity. -/
theorem localTables_common (old : V → Fin m) (obs : V → ℕ)
    (hsurj : Function.Surjective old) (returned : V → Fin m → Finset ℕ)
    (hreturned : ∀ v x, returned v x = callValues old obs x) (u v : V) :
    localTable old obs hsurj (returned u) (hreturned u) =
      localTable old obs hsurj (returned v) (hreturned v) := by
  rw [localTable_eq, localTable_eq]

theorem callValues_card_le (old : V → Fin m) (obs : V → ℕ) (x : Fin m) :
    (callValues old obs x).card ≤ (observedCounts old obs x).card + 1 := by
  have he : ((callValues old obs x).erase 1).card =
      (observedCounts old obs x).card := by
    rw [callValues_erase, Finset.card_image_of_injective]
    exact fun a b h => Nat.add_right_cancel h
  have := Finset.pred_card_le_card_erase (s := callValues old obs x) (a := 1)
  omega

theorem total_callValues_card_le (old : V → Fin m) (obs : V → ℕ)
    (hsurj : Function.Surjective old) :
    (∑ x, (callValues old obs x).card) ≤
      2 * (fromObservations old obs hsurj).size := by
  let C := fromObservations old obs hsurj
  have hle := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset (Fin m))) =>
    callValues_card_le old obs x)
  have hsum : (∑ x, ((observedCounts old obs x).card + 1)) = C.size + m := by
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    rw [C.size_eq_sum_card]
    rfl
  rw [hsum] at hle
  have := C.old_size_le
  dsimp only [C] at hle this
  omega

/-- The test round plus the actual durations of the sequential class calls. -/
def elapsed {m : ℕ} (duration : Fin m → ℕ) : ℕ := 1 + ∑ x, duration x

theorem elapsed_le (old : V → Fin m) (obs : V → ℕ)
    (hsurj : Function.Surjective old) (U B : ℕ) (duration : Fin m → ℕ)
    (hcost : ∀ x, duration x ≤ 5 * U * (callValues old obs x).card * B) :
    elapsed duration ≤ 1 + 10 * U * (fromObservations old obs hsurj).size * B := by
  have hs := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset (Fin m))) => hcost x)
  have he : (∑ x, 5 * U * (callValues old obs x).card * B) =
      5 * U * (∑ x, (callValues old obs x).card) * B := by
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [he] at hs
  have hb := total_callValues_card_le old obs hsurj
  have hm := Nat.mul_le_mul_right B (Nat.mul_le_mul_left (5 * U) hb)
  unfold elapsed
  nlinarith

/-- Exact physical duration, using `U-1` rounds per Flood block. The single
test round precedes the sequential calls. DistinctExecution connects each
instrumented count here to the literal local execution. -/
def duration (U : ℕ) (old : V → Fin m) (obs : V → ℕ) : ℕ :=
  elapsed (fun x => (U - 1) *
    (DistinctValues.distinctWithCost (callValues old obs x)).2)

/-- Exact starting time of the `k`th class call. This formula is a semantic
description of sequential return-and-invoke scheduling, not a global input
read by the agents. -/
def callStart (start U : ℕ) (old : V → Fin m) (obs : V → ℕ) (k : ℕ) : ℕ :=
  start + 1 + ∑ x ∈ Finset.univ.filter (fun x : Fin m => x.val < k),
    (U - 1) * (DistinctValues.distinctWithCost (callValues old obs x)).2

@[simp] theorem callStart_zero (start U : ℕ) (old : V → Fin m) (obs : V → ℕ) :
    callStart start U old obs 0 = start + 1 := by
  simp [callStart]

theorem callStart_successor (start U : ℕ) (old : V → Fin m) (obs : V → ℕ)
    (x : Fin m) :
    callStart start U old obs (x.val + 1) = callStart start U old obs x.val +
      (U - 1) * (DistinctValues.distinctWithCost (callValues old obs x)).2 := by
  have hf : Finset.univ.filter (fun y : Fin m => y.val < x.val + 1) =
      insert x (Finset.univ.filter (fun y : Fin m => y.val < x.val)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hy
      by_cases he : y.val = x.val
      · exact Or.inl (Fin.ext he)
      · exact Or.inr (by omega)
    · rintro (rfl | hy) <;> omega
  unfold callStart
  rw [hf, Finset.sum_insert (by simp)]
  omega

theorem callStart_end (start U : ℕ) (old : V → Fin m) (obs : V → ℕ) :
    callStart start U old obs m = start + duration U old obs := by
  simp [callStart, duration, elapsed, Nat.add_assoc]

theorem duration_bound [Nonempty V] (old : V → Fin m) (obs : V → ℕ)
    (hsurj : Function.Surjective old) (U M : ℕ)
    (hbound : ∀ x v, callInput old obs x v ≤ M) :
    duration U old obs ≤
      1 + 10 * U * (fromObservations old obs hsurj).size * Nat.clog 2 (M + 1) := by
  apply elapsed_le
  intro x
  apply DistinctValues.distinct_round_bound
  · exact Finset.univ_nonempty.image _
  · intro z hz
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hz
    exact callInput_positive old obs x v
  · intro z hz
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hz
    exact hbound x v

end EncodedCalls

section TestRound

variable {V : Type*} [Fintype V] {m : ℕ}

/-- The test round's single broadcast bit is computed from the old label. -/
def testBit (old : V → Fin m) (S : Finset (Fin m)) (v : V) : Bool := decide (old v ∈ S)

/-- Local computation on the two actual received neighbor counts. -/
def selectOpposite (oldLabel : Fin m) (S : Finset (Fin m)) (zeros ones : ℕ) : ℕ :=
  if oldLabel ∈ S then zeros else ones

noncomputable def received (G : SimpleGraph V) (bits : V → Bool) (bit : Bool)
    (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun u => G.Adj v u ∧ bits u = bit)).card

/-- The integer actually observed by the test-round broadcast/count step. -/
noncomputable def oppositeCount (G : SimpleGraph V) (old : V → Fin m)
    (S : Set (Fin m)) (v : V) : ℕ := by
  classical
  exact if old v ∈ S then
    (Finset.univ.filter (fun u => G.Adj v u ∧ old u ∉ S)).card
  else (Finset.univ.filter (fun u => G.Adj v u ∧ old u ∈ S)).card

theorem testRound_observation (G : SimpleGraph V) (old : V → Fin m)
    (S : Finset (Fin m)) (v : V) :
    selectOpposite (old v) S (received G (testBit old S) false v)
      (received G (testBit old S) true v) = oppositeCount G old (↑S) v := by
  classical
  simp [selectOpposite, received, testBit, oppositeCount]

theorem oppositeCount_eq_degree (G : SimpleGraph V) (old : V → Fin m)
    (S : Set (Fin m)) (v : V) :
    (oppositeCount G old S v : ℝ) =
      ConstraintRound.oppositeDegree G (old ⁻¹' S) v := by
  classical
  simp only [oppositeCount, ConstraintRound.oppositeDegree, Set.mem_preimage]
  split_ifs <;>
    simp [ConstraintRound.edgeWeight, Finset.sum_boole, Finset.filter_filter, and_comm]

theorem oppositeCount_lt_card (G : SimpleGraph V) (old : V → Fin m)
    (S : Set (Fin m)) (v : V) : oppositeCount G old S v < Fintype.card V := by
  classical
  have hbound (P : V → Prop) [DecidablePred P] :
      (Finset.univ.filter (fun u => G.Adj v u ∧ P u)).card < Fintype.card V := by
    apply Finset.card_lt_univ_of_notMem (x := v)
    simp
  unfold oppositeCount
  split_ifs <;> exact hbound _

theorem test_callInput_bound (G : SimpleGraph V) (old : V → Fin m)
    (S : Set (Fin m)) (x : Fin m) (v : V) :
    callInput old (oppositeCount G old S) x v ≤ Fintype.card V + 1 := by
  have := oppositeCount_lt_card G old S v
  unfold callInput
  split_ifs <;> omega

theorem test_duration_bound [Nonempty V] (G : SimpleGraph V) (old : V → Fin m)
    (S : Set (Fin m)) (hsurj : Function.Surjective old) (U : ℕ)
    (hU : Fintype.card V ≤ U) :
    duration U old (oppositeCount G old S) ≤
      11 * U * (fromObservations old (oppositeCount G old S) hsurj).size *
        Nat.clog 2 (Fintype.card V + 2) := by
  have hb := duration_bound old (oppositeCount G old S) hsurj U
    (Fintype.card V + 1) (test_callInput_bound G old S)
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos
  have hu : 1 ≤ U := hn.trans hU
  have hm : 1 ≤ (fromObservations old (oppositeCount G old S) hsurj).size := by
    obtain ⟨v⟩ := ‹Nonempty V›
    exact Nat.zero_lt_of_lt (refinedLabel old (oppositeCount G old S) hsurj v).isLt
  have hl : 1 ≤ Nat.clog 2 (Fintype.card V + 2) := by
    simpa [Nat.add_assoc] using
      DistinctValues.discovered_length_positive (Fintype.card V + 1) (by omega)
  have hp : 1 ≤ U * (fromObservations old (oppositeCount G old S) hsurj).size *
      Nat.clog 2 (Fintype.card V + 2) := by
    simpa using Nat.mul_le_mul (Nat.mul_le_mul hu hm) hl
  simp only [Nat.add_assoc] at hb
  nlinarith

end TestRound

end OneBit.CompactRefinement
