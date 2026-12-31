import OneBit.LowerBound
import OneBit.Adversary
import OneBit.HistoryRun

/-!
# Sparse encoding of genuine local histories and the finite execution lower bound
-/
namespace OneBit.ExecutionLowerBound

open scoped BigOperators

/-- A sparse transcript records its active set and an observation at each active
round. Observations are indexed by the set itself, avoiding arbitrary orderings. -/
abbrev SparseRecord (T D R : ℕ) :=
  Σ r : Fin (R + 1), Σ s : ↥((Finset.univ : Finset (Fin T)).powersetCard r.val),
    (↥s.val → Fin D)

noncomputable def record (T D R : ℕ) (s : Finset (Fin T)) (hs : s.card ≤ R)
    (history : Fin T → Fin D) : SparseRecord T D R :=
  ⟨⟨s.card, by omega⟩, ⟨⟨s, by simp⟩, fun t => history t.val⟩⟩

/-- Recover the active support from a record. -/
def support {T D R : ℕ} (c : SparseRecord T D R) : Finset (Fin T) := c.2.1.val

/-- Read the recorded observation, when a round belongs to the active support. -/
def readAt {T D R : ℕ} (c : SparseRecord T D R) (t : Fin T) : Option (Fin D) :=
  if ht : t ∈ support c then some (c.2.2 ⟨t, ht⟩) else none

@[simp] theorem support_record (T D R : ℕ) (s : Finset (Fin T)) (hs : s.card ≤ R)
    (history : Fin T → Fin D) : support (record T D R s hs history) = s := rfl

@[simp] theorem readAt_record (T D R : ℕ) (s : Finset (Fin T)) (hs : s.card ≤ R)
    (history : Fin T → Fin D) (t : Fin T) :
    readAt (record T D R s hs history) t = if t ∈ s then some (history t) else none := by
  unfold readAt record support
  split_ifs <;> rfl

/-- Equality of concrete records implies equal supports and equal active
observations; no encoding-injectivity hypothesis is supplied. -/
theorem record_eq_observations {T D R : ℕ}
    {s₁ s₂ : Finset (Fin T)} {hs₁ : s₁.card ≤ R} {hs₂ : s₂.card ≤ R}
    {h₁ h₂ : Fin T → Fin D}
    (h : record T D R s₁ hs₁ h₁ = record T D R s₂ hs₂ h₂) :
    s₁ = s₂ ∧ ∀ t ∈ s₁, h₁ t = h₂ t := by
  have hs : s₁ = s₂ := congrArg support h
  refine ⟨hs, ?_⟩
  intro t ht
  have he := congrArg (fun c => readAt c t) h
  simpa only [readAt_record, if_pos ht, if_pos (hs ▸ ht), Option.some.injEq] using he

/-- Exact cardinality of the observation-indexed sparse code. -/
theorem sparseRecord_card (T D R : ℕ) :
    Fintype.card (SparseRecord T D R) =
      ∑ r ∈ Finset.range (R + 1), Nat.choose T r * D ^ r := by
  classical
  rw [Fintype.card_sigma]
  have hinner : ∀ r : Fin (R + 1),
      Fintype.card (Σ s : ↥((Finset.univ : Finset (Fin T)).powersetCard r.val),
        (↥s.val → Fin D)) = Nat.choose T r.val * D ^ r.val := by
    intro r
    rw [Fintype.card_sigma]
    have heq : ∀ s : ↥((Finset.univ : Finset (Fin T)).powersetCard r.val),
        Fintype.card (↥s.val → Fin D) = D ^ r.val := by
      intro s
      have hs := (Finset.mem_powersetCard.mp s.property).2
      simp [hs]
    simp_rw [heq]
    simp
  simp_rw [hinner]
  exact Fin.sum_univ_eq_sum_range (fun r => Nat.choose T r * D ^ r) (R + 1)

/-- Active support and observations determine a forced deterministic history. -/
theorem equal_records_force_equal_histories {T D R : ℕ}
    (predict : (t : Fin T) → (Fin t.val → Fin D) → Fin D)
    {s₁ s₂ : Finset (Fin T)} {hs₁ : s₁.card ≤ R} {hs₂ : s₂.card ≤ R}
    {h₁ h₂ : Fin T → Fin D}
    (heq : record T D R s₁ hs₁ h₁ = record T D R s₂ hs₂ h₂)
    (hforce₁ : ∀ t ∉ s₁, h₁ t = predict t
      (fun k => h₁ ⟨k.val, lt_trans k.isLt t.isLt⟩))
    (hforce₂ : ∀ t ∉ s₂, h₂ t = predict t
      (fun k => h₂ ⟨k.val, lt_trans k.isLt t.isLt⟩)) : h₁ = h₂ := by
  obtain ⟨hs, hobs⟩ := record_eq_observations heq
  apply LowerBound.forced_history_ext T predict s₁ h₁ h₂ hobs hforce₁
  intro t ht
  apply hforce₂
  simpa only [← hs] using ht

/-- An anonymous deterministic algorithm, with all common knowledge captured in
its fixed functions. Local histories contain the input, leader flag and the
number (0,1,2) of one-bits observed in each preceding degree-two round. -/
structure Algorithm (M : ℕ) where
  send : (t : ℕ) → Fin (M + 1) → Bool → (Fin t → Fin 3) → Bool
  output : (t : ℕ) → Fin (M + 1) → Bool → (Fin t → Fin 3) → Finset (Fin (M + 1))

/-- The inactive observation predicted from a nonleader's own local history. -/
def prediction {M : ℕ} (A : Algorithm M) (input : Fin M) (t : ℕ)
    (history : Fin t → Fin 3) : Fin 3 :=
  if A.send t input.castSucc false history then ⟨2, by decide⟩ else ⟨0, by decide⟩

/-- Every selection is an actual m-element nonleader input set. -/
abbrev Selection (M m : ℕ) :=
  ↥((Finset.univ : Finset (Fin M)).powersetCard m)

@[simp] theorem selection_card (M m : ℕ) :
    Fintype.card (Selection M m) = Nat.choose M m := by simp

@[simp] theorem selected_card {M m : ℕ} (S : Selection M m) :
    Fintype.card ↥S.val = m := by
  simpa using (Finset.mem_powersetCard.mp S.property).2

/-- Correct output of a selected execution, including the reserved leader input. -/
def correctOutput {M m : ℕ} (S : Selection M m) : Finset (Fin (M + 1)) :=
  insert (Fin.last M) (S.val.image Fin.castSucc)

/-- Different selections have different full input sets. -/
theorem correctOutput_injective (M m : ℕ) :
    Function.Injective (@correctOutput M m) := by
  intro S S' h
  have hnot : ∀ s : Finset (Fin M), Fin.last M ∉ s.image Fin.castSucc := by
    intro s
    simp only [Finset.mem_image, not_exists, not_and]
    intro x _
    exact Fin.castSucc_ne_last x
  have hi := LowerBound.insert_leader_injective (Fin.last M)
    (hnot S.val) (hnot S'.val) h
  apply Subtype.ext
  exact Finset.image_injective (Fin.castSucc_injective M) hi

/-- Quiet pairs are concrete selections and nonleader vertices. -/
abbrev QuietPair {M m T : ℕ} (active : (S : Selection M m) → ↥S.val → Finset (Fin T))
    (R : ℕ) := Σ S : Selection M m, {v : ↥S.val // (active S v).card ≤ R}

/-- Encode the input and the actual sparse observations of a quiet pair. -/
noncomputable def encodePair {M m T R : ℕ}
    (active : (S : Selection M m) → ↥S.val → Finset (Fin T))
    (history : (S : Selection M m) → ↥S.val → Fin T → Fin 3)
    (q : QuietPair active R) : Fin M × SparseRecord T 3 R :=
  (q.2.val.val, record T 3 R (active q.1 q.2.val) q.2.property (history q.1 q.2.val))

/-- Two different agents of a single selection have distinct encoded inputs. -/
theorem equal_selection_code_implies_pair_eq {M m T R : ℕ}
    (active : (S : Selection M m) → ↥S.val → Finset (Fin T))
    (history : (S : Selection M m) → ↥S.val → Fin T → Fin 3)
    {q r : QuietPair active R} (hS : q.1 = r.1)
    (hcode : encodePair active history q = encodePair active history r) : q = r := by
  rcases q with ⟨S, v⟩
  rcases r with ⟨S', w⟩
  dsimp only at hS
  subst S'
  have hvw : v = w := by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg Prod.fst hcode
  cases hvw
  rfl

/-- Concrete sparse records reconstruct histories from the algorithm's own
prediction; encoding injectivity is derived instead of assumed. -/
theorem equal_codes_imply_history_eq {M m T R : ℕ} (A : Algorithm M)
    (active : (S : Selection M m) → ↥S.val → Finset (Fin T))
    (history : (S : Selection M m) → ↥S.val → Fin T → Fin 3)
    (hforced : ∀ S v t, t ∉ active S v → history S v t =
      prediction A v.val t.val (fun k => history S v ⟨k.val, lt_trans k.isLt t.isLt⟩))
    {q r : QuietPair active R}
    (hcode : encodePair active history q = encodePair active history r) :
    history q.1 q.2.val = history r.1 r.2.val := by
  have hinput : q.2.val.val = r.2.val.val := congrArg Prod.fst hcode
  have hrecord := congrArg Prod.snd hcode
  apply equal_records_force_equal_histories
    (hs₁ := q.2.property) (hs₂ := r.2.property)
    (fun t h => prediction A q.2.val.val t.val h) hrecord
  · exact hforced q.1 q.2.val
  · intro t ht
    rw [hinput]
    exact hforced r.1 r.2.val t ht

/-- Double counting guarantees enough concrete quiet pairs for the selected
execution family. -/
theorem quietPair_card_lower {M m T R : ℕ}
    (active : (S : Selection M m) → ↥S.val → Finset (Fin T))
    (hactivity : ∀ S : Selection M m, ∑ v : ↥S.val, (active S v).card ≤ 4 * T)
    (hR : 8 * T ≤ m * R) :
    m * Nat.choose M m ≤ 2 * Fintype.card (QuietPair active R) := by
  classical
  have hS : ∀ S : Selection M m,
      m ≤ 2 * Fintype.card {v : ↥S.val // (active S v).card ≤ R} := by
    intro S
    have hcS : Fintype.card ↥S.val = m := selected_card S
    have hquiet := LowerBound.at_least_half_quiet (fun v : ↥S.val => (active S v).card)
      (4 * T) R (hactivity S) (by rw [hcS]; omega)
    rw [hcS] at hquiet
    rw [Fintype.card_subtype]
    exact hquiet
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Selection M m)))
    (fun S _ => hS S)
  simpa [Fintype.card_sigma, Finset.mul_sum, Nat.mul_comm] using hsum

/-- The finite indistinguishability theorem for actual history families. For
an active budget of four agents per round and the explicit counting inequality,
no anonymous deterministic algorithm is correct at every selected execution. -/
theorem finite_history_family_lower_bound {M m T R : ℕ} (A : Algorithm M)
    (active : (S : Selection M m) → ↥S.val → Finset (Fin T))
    (history : (S : Selection M m) → ↥S.val → Fin T → Fin 3)
    (hforced : ∀ S v t, t ∉ active S v → history S v t =
      prediction A v.val t.val (fun k => history S v ⟨k.val, lt_trans k.isLt t.isLt⟩))
    (hactivity : ∀ S : Selection M m, ∑ v : ↥S.val, (active S v).card ≤ 4 * T)
    (hR : 8 * T ≤ m * R)
    (hcount : 2 * (M * ∑ r ∈ Finset.range (R + 1), Nat.choose T r * 3 ^ r) <
      m * Nat.choose M m) :
    ∃ (S : Selection M m) (v : ↥S.val),
      A.output T v.val.castSucc false (history S v) ≠ correctOutput S := by
  classical
  by_contra! hcorrect
  have hinj : Function.Injective (encodePair active history : QuietPair active R → _) := by
    intro q r hcode
    have hhist := equal_codes_imply_history_eq A active history hforced hcode
    have hinput : q.2.val.val = r.2.val.val := congrArg Prod.fst hcode
    have hout : correctOutput q.1 = correctOutput r.1 := by
      rw [← hcorrect q.1 q.2.val, ← hcorrect r.1 r.2.val, hhist, hinput]
    exact equal_selection_code_implies_pair_eq active history
      (correctOutput_injective M m hout) hcode
  have hupper := Fintype.card_le_of_injective (encodePair active history) hinj
  rw [Fintype.card_prod, Fintype.card_fin, sparseRecord_card] at hupper
  have hlower := quietPair_card_lower active hactivity hR
  omega

/-- The actual agents of a selected execution: one leader and one agent for
each selected nonleader input. -/
abbrev Population {M m : ℕ} (S : Selection M m) := Option ↥S.val

@[simp] theorem population_card {M m : ℕ} (S : Selection M m) :
    Fintype.card (Population S) = m + 1 := by
  rw [Fintype.card_option, selected_card]

/-- Each nonleader carries its own selected value, and the leader uses the
reserved final universe value. -/
def vertexInput {M m : ℕ} (S : Selection M m) : Population S → Fin (M + 1)
  | none => Fin.last M
  | some v => v.val.castSucc

/-- Exactly the extra vertex is leader-flagged. -/
def leaderFlag {M m : ℕ} {S : Selection M m} : Population S → Bool
  | none => true
  | some _ => false

theorem unique_leader {M m : ℕ} (S : Selection M m) :
    ∃! v : Population S, leaderFlag v = true := by
  refine ⟨none, rfl, ?_⟩
  intro v hv
  cases v with
  | none => rfl
  | some v => simp [leaderFlag] at hv

theorem vertexInput_injective {M m : ℕ} (S : Selection M m) :
    Function.Injective (vertexInput S) := by
  intro v w h
  cases v with
  | none =>
    cases w with
    | none => rfl
    | some w => exact False.elim (Fin.castSucc_ne_last w.val h.symm)
  | some v =>
    cases w with
    | none => exact False.elim (Fin.castSucc_ne_last v.val h)
    | some w =>
      have hvw : v = w := Subtype.ext ((Fin.castSucc_injective M) h)
      exact congrArg some hvw

/-- The declared correct output equals the input set of the actual agents. -/
theorem correctOutput_eq_actual_inputs {M m : ℕ} (S : Selection M m) :
    correctOutput S = Finset.univ.image (vertexInput S) := by
  classical
  ext x
  simp only [correctOutput, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (hx | ⟨v, hv, hval⟩)
    · exact ⟨none, hx.symm⟩
    · exact ⟨some ⟨v, hv⟩, hval⟩
  · rintro ⟨v, hv⟩
    cases v with
    | none => exact Or.inl hv.symm
    | some v => exact Or.inr ⟨v.val, v.property, hv⟩

/-- At least two nonleaders make these populations eligible for simple rings. -/
theorem population_at_least_three {M m : ℕ} (hm : 2 ≤ m) (S : Selection M m) :
    3 ≤ Fintype.card (Population S) := by rw [population_card]; omega

/-- The one-round response of the explicit sparse-ring adversary, packaged
in the actual three-symbol observation alphabet. -/
noncomputable def ringObservation {V : Type*} [Fintype V]
    (hn : 3 ≤ Fintype.card V) (bits : V → Bool) (v : V) : Fin 3 :=
  ⟨Adversary.observation (Adversary.chosenGraph hn bits) bits v,
    by have := Adversary.chosenGraph_observation_le_two hn bits v; omega⟩

/-- The observed symbol on an inactive round is exactly the own-bit prediction. -/
theorem ringObservation_inactive {V : Type*} [Fintype V]
    (hn : 3 ≤ Fintype.card V) (bits : V → Bool) (v : V)
    (hv : ¬Adversary.Active (Adversary.chosenGraph hn bits) bits v) :
    ringObservation hn bits v =
      if bits v then (⟨2, by decide⟩ : Fin 3) else ⟨0, by decide⟩ := by
  apply Fin.ext
  have h := Adversary.chosenGraph_inactive_observation hn bits v hv
  cases hb : bits v <;> simpa [ringObservation, hb] using h

/-- Anonymity is explicit: different vertices invoke the same send function,
with only their input, leader bit and preceding observations as local data. -/
def localSend {M m : ℕ} (A : Algorithm M) (S : Selection M m)
    (t : ℕ) (v : Population S) (history : Fin t → Fin 3) : Bool :=
  A.send t (vertexInput S v) (leaderFlag v) history

/-- Full infinite causal execution against the actual sparse-ring adversary. -/
noncomputable def execHistory {M m : ℕ} (A : Algorithm M) (hm : 2 ≤ m)
    (S : Selection M m) : (t : ℕ) → Population S → Fin t → Fin 3 :=
  HistoryRun.run (localSend A S) (ringObservation (population_at_least_three hm S))

/-- Broadcast vector of the adaptive execution in round t. -/
noncomputable def execBits {M m : ℕ} (A : Algorithm M) (hm : 2 ≤ m)
    (S : Selection M m) (t : ℕ) : Population S → Bool :=
  HistoryRun.bits (localSend A S) (ringObservation (population_at_least_three hm S)) t

/-- Actual graph selected after the outgoing bits of round t are determined. -/
noncomputable def execGraph {M m : ℕ} (A : Algorithm M) (hm : 2 ≤ m)
    (S : Selection M m) (t : ℕ) : SimpleGraph (Population S) :=
  Adversary.chosenGraph (population_at_least_three hm S) (execBits A hm S t)

/-- Every graph of the concrete infinite execution is a connected ring, has
degree two, and obeys the four-active-vertices bound. -/
theorem execGraph_sparse {M m : ℕ} (A : Algorithm M) (hm : 2 ≤ m)
    (S : Selection M m) (t : ℕ) :
    Adversary.IsSparseRing (execBits A hm S t) (execGraph A hm S t) :=
  Adversary.chosenGraph_spec (population_at_least_three hm S) (execBits A hm S t)

/-- The actual active rounds of a vertex in the first T rounds. -/
noncomputable def activeRounds {M m : ℕ} (A : Algorithm M) (hm : 2 ≤ m)
    (S : Selection M m) (T : ℕ) (v : Population S) : Finset (Fin T) := by
  classical
  exact Finset.univ.filter (fun t =>
    Adversary.Active (execGraph A hm S t.val) (execBits A hm S t.val) v)

/-- Nonleader histories of the concrete execution family. -/
noncomputable def nonleaderHistory {M m : ℕ} (A : Algorithm M) (hm : 2 ≤ m) (T : ℕ)
    (S : Selection M m) (v : ↥S.val) : Fin T → Fin 3 :=
  execHistory A hm S T (some v)

/-- Nonleader active sets of the concrete execution family. -/
noncomputable def nonleaderActive {M m : ℕ} (A : Algorithm M) (hm : 2 ≤ m) (T : ℕ)
    (S : Selection M m) (v : ↥S.val) : Finset (Fin T) :=
  activeRounds A hm S T (some v)

/-- Forced observations for genuinely inactive rounds of the actual execution,
including the causal-prefix identification with the algorithm's earlier state. -/
theorem execution_forced {M m : ℕ} (A : Algorithm M) (hm : 2 ≤ m) (T : ℕ)
    (S : Selection M m) (v : ↥S.val) (t : Fin T)
    (ht : t ∉ nonleaderActive A hm T S v) :
    nonleaderHistory A hm T S v t = prediction A v.val t.val
      (fun k => nonleaderHistory A hm T S v ⟨k.val, lt_trans k.isLt t.isLt⟩) := by
  classical
  have hinactive : ¬Adversary.Active (execGraph A hm S t.val)
      (execBits A hm S t.val) (some v) := by
    simpa only [nonleaderActive, activeRounds, Finset.mem_filter, Finset.mem_univ,
      true_and] using ht
  unfold nonleaderHistory execHistory
  rw [HistoryRun.prefix (localSend A S)
    (ringObservation (population_at_least_three hm S)) t.isLt (some v)]
  rw [HistoryRun.run_history]
  have hf := ringObservation_inactive (population_at_least_three hm S)
    (execBits A hm S t.val) (some v) hinactive
  change ringObservation _ (execBits A hm S t.val) (some v) = _
  rw [hf]
  rfl

attribute [local instance] Classical.propDecidable

/-- Restricting active-agent counting to nonleaders cannot increase the bound. -/
theorem nonleader_round_activity {M m : ℕ} (A : Algorithm M) (hm : 2 ≤ m)
    (S : Selection M m) (t : ℕ) :
    ∑ v : ↥S.val, (if Adversary.Active (execGraph A hm S t) (execBits A hm S t)
      (some v) then 1 else 0) ≤ 4 := by
  classical
  have hall : (∑ v : Population S, if
      Adversary.Active (execGraph A hm S t) (execBits A hm S t) v then 1 else 0) ≤ 4 := by
    have h := (execGraph_sparse A hm S t).2.2.2
    simpa [Adversary.activeVertices] using h
  rw [Fintype.sum_option] at hall
  omega

/-- Double-counting actual graph activity establishes the full execution-family
budget required by the sparse-history argument. -/
theorem execution_activity_budget {M m : ℕ} (A : Algorithm M) (hm : 2 ≤ m) (T : ℕ)
    (S : Selection M m) :
    ∑ v : ↥S.val, (nonleaderActive A hm T S v).card ≤ 4 * T := by
  classical
  have h := LowerBound.aggregate_activity_bound
    (fun (v : ↥S.val) (t : Fin T) => if
      Adversary.Active (execGraph A hm S t.val) (execBits A hm S t.val) (some v)
      then 1 else 0) 4 (fun t => nonleader_round_activity A hm S t.val)
  simpa [nonleaderActive, activeRounds] using h

/-- The finite lower bound for every anonymous deterministic algorithm, with no
execution, encoding, quietness, or reconstruction hypotheses. The graphs are
the actual adaptive connected rings provided by execGraph_sparse. -/
theorem finite_adversarial_lower_bound {M m T R : ℕ} (A : Algorithm M) (hm : 2 ≤ m)
    (hR : 8 * T ≤ m * R)
    (hcount : 2 * (M * ∑ r ∈ Finset.range (R + 1), Nat.choose T r * 3 ^ r) <
      m * Nat.choose M m) :
    ∃ (S : Selection M m) (v : ↥S.val),
      A.output T v.val.castSucc false (execHistory A hm S T (some v)) ≠ correctOutput S := by
  exact finite_history_family_lower_bound A (nonleaderActive A hm T)
    (nonleaderHistory A hm T) (execution_forced A hm T)
    (execution_activity_budget A hm T) hR hcount

end OneBit.ExecutionLowerBound
