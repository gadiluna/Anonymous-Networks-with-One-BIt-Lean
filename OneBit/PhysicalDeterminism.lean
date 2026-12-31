import OneBit.MultisetCommunication

/-! Uniqueness for the one-bit physical step relation and its halted traces. -/
namespace OneBit.PhysicalDeterminism

open OneBit OneBit.FrequencyCommunication
variable {V : Type*} [Fintype V] [Nonempty V]

theorem step_unique {G : ℕ → SimpleGraph V} {U : ℕ}
    {a b c : V → LocalState} (hb : PhysicalStep G U a b) (hc : PhysicalStep G U a c) :
    b = c := by
  classical
  obtain ⟨m,r,clock,labels,origin,rows,rfl,_,C,hobs,hcounts,rfl⟩ := hb
  obtain ⟨m',r',clock',labels',origin',rows',heq,_,C',hobs',hcounts',rfl⟩ := hc
  let u : V := Classical.choice inferInstance
  have hm := congrArg LocalState.m (congrFun heq u)
  change m = m' at hm
  subst m'
  have hr := congrArg LocalState.r (congrFun heq u)
  change r = r' at hr
  subst r'
  have ht := congrArg LocalState.clock (congrFun heq u)
  change clock = clock' at ht
  subst clock'
  have hf (v : V) : labels v = labels' v ∧ origin = origin' ∧ rows = rows' := by
    have h := congrFun heq v
    simpa [common] using h
  have hlabels := funext (fun v => (hf v).1)
  subst labels'
  obtain ⟨horigin,hrows⟩ := (hf u).2
  subst origin'
  subst rows'
  have hC : C = C' := by
    funext v
    exact OneBit.CompactRefinement.Table.ext ((hcounts v).trans (hcounts' v).symm)
  subst C'
  rfl

theorem terminal_unique {G : ℕ → SimpleGraph V} {U : ℕ} {a b c : V → LocalState}
    (hb : PhysicalTrace G U a b) (hc : PhysicalTrace G U a c)
    (hbd : ∀ v, (b v).r + 1 = (b v).m) (hcd : ∀ v, (c v).r + 1 = (c v).m) :
    b = c := by
  classical
  let u : V := Classical.choice inferInstance
  induction hb with
  | refl =>
    cases hc with
    | refl => rfl
    | cons step _ => exact False.elim ((ne_of_lt (step.all_continue u)) (hbd u))
  | cons step tail ih =>
    cases hc with
    | refl => exact False.elim ((ne_of_lt (step.all_continue u)) (hcd u))
    | cons step' tail' =>
      cases step_unique step step'
      exact ih tail' hbd

/-- At the final rank even an extension of the physical trace is constant. -/
theorem terminal_absorbing {G : ℕ → SimpleGraph V} {U : ℕ} {a b : V → LocalState}
    (h : PhysicalTrace G U a b) (ha : ∀ v, (a v).r + 1 = (a v).m) : b = a := by
  cases h with
  | refl => rfl
  | cons step _ =>
    let v : V := Classical.choice inferInstance
    exact False.elim ((ne_of_lt (step.all_continue v)) (ha v))

/-- The state of any completed execution is the same as the verified one,
including for the parity encoding used by Input Multiset. -/
theorem terminal_eq_snapshot [DecidableEq V]
    (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (hU : Fintype.card V ≤ U) (x : V → ℕ) {final : V → LocalState}
    (trace : PhysicalTrace G U (initialized G hG U hU x) final)
    (halt : ∀ v, (final v).r + 1 = (final v).m) :
    final = snapshot (InputFrequencyExecution.execute G hG U x) := by
  have h := execute_realization G hG U hU x
  exact terminal_unique trace h.1 halt h.2.1

/-- Every halted physical Counting trace ends at the canonical snapshot. -/
theorem terminal_eq_counting_snapshot [DecidableEq V]
    (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (hU : Fintype.card V ≤ U) (leaders : V → Bool) {final : V → LocalState}
    (trace : PhysicalTrace G U
      (initialized G hG U hU (MultisetExecution.encoded (fun _ => 1) leaders)) final)
    (halt : ∀ v, (final v).r + 1 = (final v).m) :
    final = snapshot (MultisetExecution.frequencyState G hG U (fun _ => 1) leaders) := by
  have h := execute_realization G hG U hU (MultisetExecution.encoded (fun _ => 1) leaders)
  exact terminal_unique trace h.1 halt h.2.1

/-- The suffix clocks of an arbitrary halted physical trace agree at all agents. -/
theorem terminal_clocks_agree [DecidableEq V]
    (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (hU : Fintype.card V ≤ U) (leaders : V → Bool) {final : V → LocalState}
    (trace : PhysicalTrace G U
      (initialized G hG U hU (MultisetExecution.encoded (fun _ => 1) leaders)) final)
    (halt : ∀ v, (final v).r + 1 = (final v).m) (a b : V) :
    (final a).clock = (final b).clock := by
  rw [terminal_eq_counting_snapshot G hG U hU leaders trace halt]
  rfl

end OneBit.PhysicalDeterminism
