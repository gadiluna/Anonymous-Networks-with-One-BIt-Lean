import Mathlib

/-!
# Flood in a finite, dynamically connected simple graph

Formalization of Lemma `lem:flood-correctness` and Corollary
`cor:flood-upper-bound` of `manuscript_stacs_logN_green.tex`.

A finite set is exactly the agents whose stored bit is true. `step` is
one synchronous send/receive/update round; `run` performs exactly `k`
updates using the graph of that round. Connectivity is mathlib's actual
`SimpleGraph.Connected`, not an assumed cardinal-growth property.
-/

namespace OneBit.Flood

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The sender's old bit is broadcast on every edge. The receiver preserves
its bit or changes it to true if a neighbor's old bit was true. -/
noncomputable def step (G : SimpleGraph V) (S : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => v ∈ S ∨ ∃ u ∈ S, G.Adj u v)

@[simp] theorem mem_step (G : SimpleGraph V) (S : Finset V) (v : V) :
    v ∈ step G S ↔ v ∈ S ∨ ∃ u ∈ S, G.Adj u v := by
  classical
  simp [step]

/-- The first round uses `G 0`, the second `G 1`, and so on. -/
noncomputable def run (G : ℕ → SimpleGraph V) (S₀ : Finset V) : ℕ → Finset V
  | 0 => S₀
  | k + 1 => step (G k) (run G S₀ k)

@[simp] theorem run_zero (G : ℕ → SimpleGraph V) (S₀ : Finset V) :
    run G S₀ 0 = S₀ := rfl

@[simp] theorem run_succ (G : ℕ → SimpleGraph V) (S₀ : Finset V) (k : ℕ) :
    run G S₀ (k + 1) = step (G k) (run G S₀ k) := rfl

theorem subset_step (G : SimpleGraph V) (S : Finset V) : S ⊆ step G S := by
  intro v hv
  exact (mem_step G S v).mpr (Or.inl hv)

theorem run_mono (G : ℕ → SimpleGraph V) (S₀ : Finset V) :
    Monotone (run G S₀) := by
  apply monotone_nat_of_le_succ
  intro k
  exact subset_step (G k) (run G S₀ k)

theorem initial_subset_run (G : ℕ → SimpleGraph V) (S₀ : Finset V) (k : ℕ) :
    S₀ ⊆ run G S₀ k := by
  exact run_mono G S₀ (Nat.zero_le k)

@[simp] theorem step_empty (G : SimpleGraph V) : step G ∅ = ∅ := by
  ext v
  simp

@[simp] theorem run_empty (G : ℕ → SimpleGraph V) (k : ℕ) : run G ∅ k = ∅ := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

/-- Lemma `lem:flood-correctness`, part 1. No connectedness is needed. -/
theorem no_spontaneous_true (G : ℕ → SimpleGraph V) (S₀ : Finset V)
    (k : ℕ) {v : V} (hv : v ∈ run G S₀ k) : S₀.Nonempty := by
  by_contra h
  have hzero : S₀ = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
  simp [hzero] at hv

@[simp] theorem step_univ (G : SimpleGraph V) :
    step G (Finset.univ : Finset V) = Finset.univ := by
  ext v
  simp

/-- A genuinely graph-theoretic cut lemma, proved using a connecting walk. -/
theorem exists_edge_across_cut (G : SimpleGraph V) (hG : G.Connected)
    (S : Finset V) (hne : S.Nonempty) (hproper : S ≠ Finset.univ) :
    ∃ u ∈ S, ∃ v, v ∉ S ∧ G.Adj u v := by
  obtain ⟨u, hu⟩ := hne
  have hout : ∃ v, v ∉ S := by
    by_contra h
    push Not at h
    exact hproper (Finset.eq_univ_iff_forall.mpr h)
  obtain ⟨v, hv⟩ := hout
  obtain ⟨p⟩ := hG.preconnected u v
  obtain ⟨d, _, hdS, hdout⟩ := p.exists_boundary_dart (S : Set V) hu hv
  exact ⟨d.fst, hdS, d.snd, hdout, d.adj⟩

/-- Every nonempty proper informed set gains at least one agent per round. -/
theorem card_step_grows (G : SimpleGraph V) (hG : G.Connected)
    (S : Finset V) (hne : S.Nonempty) (hproper : S ≠ Finset.univ) :
    S.card + 1 ≤ (step G S).card := by
  obtain ⟨u, hu, v, hv, huv⟩ := exists_edge_across_cut G hG S hne hproper
  have hstrict : S ⊂ step G S := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨subset_step G S, ?_⟩
    intro heq
    have hvstep : v ∈ step G S := (mem_step G S v).mpr (Or.inr ⟨u, hu, huv⟩)
    rw [← heq] at hvstep
    exact hv hvstep
  exact Finset.card_lt_card hstrict

/-- Until everyone is informed, the informed cardinality grows by at least
one at every round. -/
theorem saturated_or_card_growth (G : ℕ → SimpleGraph V)
    (hG : ∀ k, (G k).Connected) (S₀ : Finset V) (hne : S₀.Nonempty) (k : ℕ) :
    run G S₀ k = Finset.univ ∨ S₀.card + k ≤ (run G S₀ k).card := by
  induction k with
  | zero => exact Or.inr (by simp)
  | succ k ih =>
      rcases ih with hsaturated | hgrowth
      · exact Or.inl (by simp [hsaturated])
      · by_cases hfull : run G S₀ k = Finset.univ
        · exact Or.inl (by simp [hfull])
        · have hnonempty : (run G S₀ k).Nonempty := hne.mono (initial_subset_run G S₀ k)
          have hnext := card_step_grows (G k) (hG k) (run G S₀ k) hnonempty hfull
          right
          rw [run_succ]
          omega

/-- Lemma `lem:flood-correctness`, part 2, in cardinal-difference form. -/
theorem all_informed_of_rounds_ge (G : ℕ → SimpleGraph V)
    (hG : ∀ k, (G k).Connected) (S₀ : Finset V) (hne : S₀.Nonempty)
    (k : ℕ) (hk : Fintype.card V - S₀.card ≤ k) : run G S₀ k = Finset.univ := by
  rcases saturated_or_card_growth G hG S₀ hne k with hfull | hcard
  · exact hfull
  · by_contra hproper
    have hlt : (run G S₀ k).card < Fintype.card V := by
      have hs : run G S₀ k ⊂ Finset.univ :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hproper⟩
      simpa using Finset.card_lt_card hs
    have hinit : S₀.card ≤ Fintype.card V := Finset.card_le_univ _
    omega

/-- Exact manuscript statement with the initially false agents counted as
`univ \ S₀`. -/
theorem all_informed_of_complement_card_le (G : ℕ → SimpleGraph V)
    (hG : ∀ k, (G k).Connected) (S₀ : Finset V) (hne : S₀.Nonempty)
    (k : ℕ) (hk : (Finset.univ \ S₀).card ≤ k) : run G S₀ k = Finset.univ := by
  apply all_informed_of_rounds_ge G hG S₀ hne k
  simpa [Finset.card_sdiff] using hk

/-- Corollary `cor:flood-upper-bound`: the local output equals the OR of
all initial bits after `U - 1` rounds. -/
theorem upper_bound_computes_or (G : ℕ → SimpleGraph V)
    (hG : ∀ k, (G k).Connected) (S₀ : Finset V) (U : ℕ)
    (hU : Fintype.card V ≤ U) (v : V) :
    v ∈ run G S₀ (U - 1) ↔ S₀.Nonempty := by
  constructor
  · exact no_spontaneous_true G S₀ (U - 1)
  · intro hne
    have hpos : 0 < S₀.card := Finset.card_pos.mpr hne
    have hbound : Fintype.card V - S₀.card ≤ U - 1 := by omega
    rw [all_informed_of_rounds_ge G hG S₀ hne (U - 1) hbound]
    exact Finset.mem_univ v

/-- Instrumented operational semantics: the second component counts the
number of completed communication rounds. -/
noncomputable def runWithCost (G : ℕ → SimpleGraph V) (S₀ : Finset V) :
    ℕ → Finset V × ℕ
  | 0 => (S₀, 0)
  | k + 1 =>
      let prev := runWithCost G S₀ k
      (step (G k) prev.1, prev.2 + 1)

/-- Lemma `lem:flood-correctness`, part 3, together with state agreement. -/
theorem runWithCost_eq (G : ℕ → SimpleGraph V) (S₀ : Finset V) (k : ℕ) :
    runWithCost G S₀ k = (run G S₀ k, k) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [runWithCost, ih]

theorem exactly_k_rounds (G : ℕ → SimpleGraph V) (S₀ : Finset V) (k : ℕ) :
    (runWithCost G S₀ k).2 = k := by
  rw [runWithCost_eq]

/-- The finite set represented by a vector of local Boolean values. -/
def initialSet (b : V → Bool) : Finset V :=
  Finset.univ.filter (fun v => b v = true)

/-- The literal Boolean implementation of one communication round. -/
noncomputable def boolStep (G : SimpleGraph V) (b : V → Bool) (v : V) : Bool := by
  classical
  exact b v || decide (∃ u, G.Adj u v ∧ b u = true)

/-- Iteration of the literal Boolean implementation. -/
noncomputable def boolRun (G : ℕ → SimpleGraph V) (b : V → Bool) : ℕ → V → Bool
  | 0 => b
  | k + 1 => boolStep (G k) (boolRun G b k)

/-- The informed-set semantics and the literal local Boolean algorithm agree. -/
theorem boolRun_true_iff (G : ℕ → SimpleGraph V) (b : V → Bool) (k : ℕ) (v : V) :
    boolRun G b k v = true ↔ v ∈ run G (initialSet b) k := by
  induction k generalizing v with
  | zero => simp [boolRun, initialSet]
  | succ k ih =>
      classical
      simp [boolRun, boolStep, ih, and_comm]

/-- Corollary `cor:flood-upper-bound` for the literal Boolean algorithm. -/
theorem boolean_upper_bound_computes_or (G : ℕ → SimpleGraph V)
    (hG : ∀ k, (G k).Connected) (b : V → Bool) (U : ℕ)
    (hU : Fintype.card V ≤ U) (v : V) :
    boolRun G b (U - 1) v = true ↔ ∃ u, b u = true := by
  rw [boolRun_true_iff, upper_bound_computes_or G hG (initialSet b) U hU v]
  simp [initialSet, Finset.Nonempty]

end OneBit.Flood
