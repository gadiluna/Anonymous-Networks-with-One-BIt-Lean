import OneBit.IntegerCost

/-!
# Counted finite-array and cursor control

Immutable array cells contain references to already stored values. Reading a
cell, advancing a list cursor, consing a reference and a Boolean branch each
cost one. Index comparisons use the proved binary ripple comparator below;
no arbitrary function application is treated as an array read. Counters are
cost annotations, not runtime integers whose own arithmetic is charged.
-/
namespace OneBit.ArrayControlCost

open OneBit.IntegerCost
open scoped BigOperators

/-- Scan materialized (reference, flag) cells and retain flagged references. -/
def filterCounted {α : Type*} : List (α × Bool) → List α × ℕ
  | [] => ([], 1)
  | p :: ps =>
    let z := filterCounted ps
    (if p.2 then p.1 :: z.1 else z.1, z.2 + 4)

theorem filterCounted_value {α : Type*} (xs : List (α × Bool)) :
    (filterCounted xs).1 = xs.filterMap (fun p => if p.2 then some p.1 else none) := by
  induction xs with
  | nil => rfl
  | cons p ps ih => cases p with | mk a b => cases b <;> simp [filterCounted, ih]

theorem filterCounted_cost {α : Type*} (xs : List (α × Bool)) :
    (filterCounted xs).2 = 4*xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons p ps ih => simp only [filterCounted, ih, List.length_cons]; omega

/-- Copy a stored row by reading and consing references with a list cursor. -/
def copyCounted {α : Type*} : List α → List α × ℕ
  | [] => ([], 1)
  | x :: xs => let z := copyCounted xs; (x :: z.1, z.2 + 4)

theorem copyCounted_spec {α : Type*} (xs : List α) :
    copyCounted xs = (xs, 4*xs.length+1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [copyCounted, ih, List.length_cons]; congr 1

/-- Finite indices use a safely padded m+1 digit workspace. -/
def lessIndex {m : ℕ} (a b : Fin m) : Bool × ℕ :=
  let z := subtractCounted (m+1) false a.val b.val
  (z.1.2, z.2+2)

theorem index_lt_pow {m : ℕ} (i : Fin m) : i.val < 2^(m+1) := by
  have hh : m+1 < 2^(m+1) := Nat.lt_two_pow_self
  omega

theorem lessIndex_value {m : ℕ} (a b : Fin m) : (lessIndex a b).1 = decide (a < b) := by
  simp only [lessIndex, subtractCounted_spec]
  have hh := subtract_compare (m+1) a.val b.val (index_lt_pow a) (index_lt_pow b)
  cases he : (subtract (m+1) false a.val b.val).2 <;> simp_all

theorem lessIndex_cost {m : ℕ} (a b : Fin m) :
    (lessIndex a b).2 = 16*(m+1)+3 := by
  simp [lessIndex, subtractCounted_spec, subtractionTicks]

/-- Find the least stored index with one counted comparison per noninitial
cell. This program returns its computed minimum, not an oracle minimum. -/
def minCounted {m : ℕ} : List (Fin m) → Option (Fin m) × ℕ
  | [] => (none,1)
  | a :: xs =>
    let z := minCounted xs
    match z.1 with
    | none => (some a,z.2+2)
    | some b => let c := lessIndex a b
                (some (if c.1 then a else b), z.2+c.2+3)

def minimum {m : ℕ} : List (Fin m) → Option (Fin m)
  | [] => none
  | a :: xs => some (match minimum xs with | none => a | some b => min a b)

theorem minCounted_value {m : ℕ} (xs : List (Fin m)) :
    (minCounted xs).1 = minimum xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [minCounted, ih, minimum]
    cases minimum xs with
    | none => rfl
    | some b =>
      simp only [lessIndex_value]
      by_cases hab : a < b
      · simp [hab, min_eq_left hab.le]
      · simp [hab, min_eq_right (le_of_not_gt hab)]

theorem minCounted_cost {m : ℕ} (xs : List (Fin m)) :
    (minCounted xs).2 ≤ xs.length*(16*(m+1)+6)+1 := by
  induction xs with
  | nil => simp [minCounted]
  | cons a xs ih =>
    simp only [minCounted]
    split
    · simp only [List.length_cons]; nlinarith
    · simp only [lessIndex_cost, List.length_cons]; nlinarith

/-- Erasure uses two strict comparisons, hence does not assume unit-cost
comparison of arbitrarily represented numeric indices. -/
def equalIndex {m : ℕ} (a b : Fin m) : Bool × ℕ :=
  let p := lessIndex a b
  let q := lessIndex b a
  (!(p.1 || q.1),p.2+q.2+2)

theorem equalIndex_value {m : ℕ} (a b : Fin m) :
    (equalIndex a b).1 = decide (a = b) := by
  simp only [equalIndex, lessIndex_value]
  by_cases hab : a = b
  · simp [hab]
  · rcases lt_or_gt_of_ne hab with h | h <;> simp [h, hab]

theorem equalIndex_cost {m : ℕ} (a b : Fin m) :
    (equalIndex a b).2 = 32*(m+1)+8 := by
  simp only [equalIndex, lessIndex_cost]
  ring

def eraseCounted {m : ℕ} (p : Fin m) : List (Fin m) → List (Fin m) × ℕ
  | [] => ([],1)
  | a :: xs =>
    let z := eraseCounted p xs
    let e := equalIndex a p
    (if e.1 then z.1 else a :: z.1,z.2+e.2+4)

theorem eraseCounted_value {m : ℕ} (p : Fin m) (xs : List (Fin m)) :
    (eraseCounted p xs).1 = xs.filter (fun a => decide (a ≠ p)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [eraseCounted, equalIndex_value, ih]
    by_cases hap : a = p <;> simp [hap]

theorem eraseCounted_cost {m : ℕ} (p : Fin m) (xs : List (Fin m)) :
    (eraseCounted p xs).2 = xs.length*(32*(m+1)+12)+1 := by
  induction xs with
  | nil => simp [eraseCounted]
  | cons a xs ih =>
    simp only [eraseCounted, equalIndex_cost, ih, List.length_cons]
    ring

/-- Eagerly store a matrix of already computed cells. -/
def matrixCopyCounted {α : Type*} : List (List α) → List (List α) × ℕ
  | [] => ([],1)
  | row :: rows =>
    let a := copyCounted row
    let b := matrixCopyCounted rows
    (a.1 :: b.1,a.2+b.2+4)

theorem matrixCopyCounted_value {α : Type*} (rows : List (List α)) :
    (matrixCopyCounted rows).1 = rows := by
  induction rows with
  | nil => rfl
  | cons row rows ih => simp only [matrixCopyCounted, copyCounted_spec, ih]

theorem matrixCopyCounted_cost {α : Type*} (rows : List (List α)) (m : ℕ)
    (hrows : ∀ row ∈ rows, row.length ≤ m) :
    (matrixCopyCounted rows).2 ≤ rows.length*(4*m+5)+1 := by
  induction rows with
  | nil => simp [matrixCopyCounted]
  | cons row rows ih =>
    have hr := hrows row List.mem_cons_self
    have ht := ih (fun x hx => hrows x (List.mem_cons_of_mem row hx))
    simp only [matrixCopyCounted, copyCounted_spec, List.length_cons]
    nlinarith

/-- Membership in a stored index list uses actual counted index equality. -/
def memberCounted {m : ℕ} (p : Fin m) : List (Fin m) → Bool × ℕ
  | [] => (false,1)
  | a :: xs =>
    let e := equalIndex p a
    if e.1 then (true,e.2+2) else
      let z := memberCounted p xs
      (z.1,e.2+z.2+3)

theorem memberCounted_value {m : ℕ} (p : Fin m) (xs : List (Fin m)) :
    (memberCounted p xs).1 = decide (p ∈ xs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [memberCounted, equalIndex_value]
    by_cases hpa : p = a <;> simp [hpa, ih]

theorem memberCounted_cost {m : ℕ} (p : Fin m) (xs : List (Fin m)) :
    (memberCounted p xs).2 ≤ xs.length*(32*(m+1)+11)+1 := by
  induction xs with
  | nil => simp [memberCounted]
  | cons a xs ih =>
    simp only [memberCounted]
    split_ifs
    · simp only [equalIndex_cost, List.length_cons]; nlinarith
    · simp only [equalIndex_cost, List.length_cons]; nlinarith

def membershipTicks (m : ℕ) : ℕ := m*(m*(32*(m+1)+11)+1)

theorem membership_scan_bound {m : ℕ} (xs : List (Fin m)) (hx : xs.length ≤ m) :
    (∑ j : Fin m, (memberCounted j xs).2) ≤ membershipTicks m := by
  calc
    _ ≤ ∑ _j : Fin m, (m*(32*(m+1)+11)+1) := by
      apply Finset.sum_le_sum
      intro j hj
      have hh := memberCounted_cost j xs
      have hm := Nat.mul_le_mul_right (32*(m+1)+11) hx
      omega
    _ = _ := by simp [membershipTicks]

/-- The sample-cache membership scan, two Boolean filter scans, one least-index
scan, one erasure and one matrix storage pass, with fixed outer control. -/
def stepTicks (m : ℕ) : ℕ :=
  membershipTicks m + 2*(4*m+1) + (m*(16*(m+1)+6)+1) + (m*(32*(m+1)+12)+1) +
    (m*(4*m+5)+1) + 8

/-- Identity initialization uses a counted equality for each entry and a
matrix storage pass; the remaining scans and output storage fit a second
such control block. -/
def finishTicks (m : ℕ) : ℕ :=
  2*(m*m*(32*(m+1)+8) + m*(4*m+5)+1 + 4*m+1 + 8)

theorem stepTicks_bound (m : ℕ) : stepTicks m ≤ 128*(m+1)^3 := by
  unfold stepTicks membershipTicks
  nlinarith [Nat.zero_le (m^3)]

theorem finishTicks_bound (m : ℕ) : finishTicks m ≤ 256*(m+1)^3 := by
  unfold finishTicks
  nlinarith [Nat.zero_le (m^2), Nat.zero_le (m^3)]

/-- The counted finite-data scans fit the explicit polynomial control budget. -/
theorem step_scans_bound {m : ℕ} {α : Type*} (flags : List (Fin m × Bool))
    (candidates free : List (Fin m)) (p : Fin m) (rows : List (List α))
    (hfree : free.length ≤ m) (hf : flags.length ≤ m) (hc : candidates.length ≤ m) (hr : rows.length ≤ m)
    (hw : ∀ row ∈ rows, row.length ≤ m) :
    (∑ j : Fin m, (memberCounted j free).2) +
      2*(filterCounted flags).2 + (minCounted candidates).2 +
      (eraseCounted p free).2 + (matrixCopyCounted rows).2 + 8 ≤ stepTicks m := by
  have hmembership := membership_scan_bound free hfree
  have hfilter := filterCounted_cost flags
  have hmin := minCounted_cost candidates
  have herase := eraseCounted_cost p free
  have hmatrix := matrixCopyCounted_cost rows m hw
  have ha := Nat.mul_le_mul_right (16*(m+1)+6) hc
  have hb := Nat.mul_le_mul_right (32*(m+1)+12) hfree
  have hd := Nat.mul_le_mul_right (4*m+5) hr
  unfold stepTicks
  omega

theorem minimum_spec {m : ℕ} (xs : List (Fin m)) :
    (minimum xs = none → xs = []) ∧
      ∀ a, minimum xs = some a → a ∈ xs ∧ ∀ b ∈ xs, a ≤ b := by
  induction xs with
  | nil => simp [minimum]
  | cons x xs ih =>
    constructor
    · simp [minimum]
    · intro a ha
      cases he : minimum xs with
      | none =>
        have hx := ih.1 he
        subst xs
        have hxa : x = a := by simpa [minimum] using ha
        subst a
        simp
      | some y =>
        have hy := ih.2 y he
        simp only [minimum, he, Option.some.injEq] at ha
        subst a
        constructor
        · by_cases hxy : x ≤ y
          · simp [min_eq_left hxy]
          · exact List.mem_cons_of_mem _ (by simpa [min_eq_right (le_of_not_ge hxy)] using hy.1)
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · exact min_le_left _ _
          · exact (min_le_right _ _).trans (hy.2 b hb)

theorem minCounted_finset {m : ℕ} (s : Finset (Fin m)) (hs : s.Nonempty) :
    (minCounted s.toList).1 = some (s.min' hs) := by
  rw [minCounted_value]
  cases he : minimum s.toList with
  | none =>
    have hempty := (minimum_spec s.toList).1 he
    have hmem : s.min' hs ∈ s.toList := Finset.mem_toList.mpr (Finset.min'_mem s hs)
    simp [hempty] at hmem
  | some a =>
    have ha := (minimum_spec s.toList).2 a he
    have hle := ha.2 (s.min' hs) (Finset.mem_toList.mpr (Finset.min'_mem s hs))
    have hge := Finset.min'_le s a (Finset.mem_toList.mp ha.1)
    rw [le_antisymm hle hge]

/-- Materialized map: the supplied cell program returns both its value and
its own counted work. Only fixed cursor/reference work is added here. -/
def mapCounted {α β : Type*} (f : α → β × ℕ) : List α → List β × ℕ
  | [] => ([],1)
  | a :: xs =>
    let p := f a
    let q := mapCounted f xs
    (p.1 :: q.1,p.2+q.2+4)

theorem mapCounted_value {α β : Type*} (f : α → β × ℕ) (xs : List α) :
    (mapCounted f xs).1 = xs.map (fun a => (f a).1) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [mapCounted, ih, List.map_cons]

theorem mapCounted_cost {α β : Type*} (f : α → β × ℕ) (xs : List α) :
    (mapCounted f xs).2 = (xs.map (fun a => (f a).2)).sum+4*xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [mapCounted, ih, List.length_cons, List.map_cons, List.sum_cons]
    omega

/-- Build and store the identity matrix on a materialized list of indices. -/
def identityCounted {m : ℕ} (indices : List (Fin m)) : List (List ℚ) × ℕ :=
  mapCounted (fun i => mapCounted (fun j =>
    let e := equalIndex i j
    (if e.1 then (1 : ℚ) else 0,e.2)) indices) indices

theorem identityCounted_value {m : ℕ} (indices : List (Fin m)) :
    (identityCounted indices).1 = indices.map (fun i =>
      indices.map (fun j => if i = j then (1 : ℚ) else 0)) := by
  simp [identityCounted, mapCounted_value, equalIndex_value]

theorem identityCounted_cost {m : ℕ} (indices : List (Fin m)) :
    (identityCounted indices).2 =
      indices.length^2*(32*(m+1)+8)+indices.length*(4*indices.length+5)+1 := by
  simp only [identityCounted, mapCounted_cost, equalIndex_cost]
  simp only [List.map_const', List.sum_replicate, smul_eq_mul]
  ring

/-- Initialize the identity and execute the final least-index, sign-filter
and result-storage passes using the counted cursor programs. -/
theorem finish_scans_bound {m : ℕ} {α : Type*} (indices candidates : List (Fin m))
    (flags : List (Fin m × Bool)) (values : List α)
    (hi : indices.length ≤ m) (hc : candidates.length ≤ m)
    (hf : flags.length ≤ m) (hv : values.length ≤ m) :
    (identityCounted indices).2 + (minCounted candidates).2 +
      (filterCounted flags).2 + (copyCounted values).2 + 8 ≤ finishTicks m := by
  have hid := identityCounted_cost indices
  have hmin := minCounted_cost candidates
  have hfilter := filterCounted_cost flags
  have hcopy := congrArg Prod.snd (copyCounted_spec values)
  have hi2 := Nat.pow_le_pow_left hi 2
  have ht := Nat.mul_le_mul_right (32*(m+1)+8) hi2
  have hu := Nat.mul_le_mul hi (show 4*indices.length+5 ≤ 4*m+5 by omega)
  have hc' := Nat.mul_le_mul_right (16*(m+1)+6) hc
  unfold finishTicks
  dsimp only at hcopy
  nlinarith [Nat.zero_le (m^2), Nat.zero_le (m^3)]

end OneBit.ArrayControlCost
