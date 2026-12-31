import OneBit.Ring

/-!
# A sparse-activity ring for every Boolean broadcast vector

The agents are first bijectively placed in two contiguous blocks. Pulling
back the simple cycle along this placement gives an actual connected ring
on the original finite vertex type. All observations count actual neighbors.
-/
namespace OneBit.Adversary

variable {V : Type*} [Fintype V]

/-- Neighbors as an explicit finite set; no decidable-graph parameter leaks
into the execution interface. -/
noncomputable def neighbors (G : SimpleGraph V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun u => G.Adj v u)

noncomputable def neighborCount (G : SimpleGraph V) (v : V) : ℕ :=
  (neighbors G v).card

/-- Activity is defined from the actual communication edges. -/
def Active (G : SimpleGraph V) (b : V → Bool) (v : V) : Prop :=
  ∃ u, G.Adj v u ∧ b u ≠ b v

noncomputable def activeVertices (G : SimpleGraph V) (b : V → Bool) : Finset V := by
  classical
  exact Finset.univ.filter (Active G b)

/-- Actual number of received one-bits. -/
noncomputable def observation (G : SimpleGraph V) (b : V → Bool) (v : V) : ℕ := by
  classical
  exact ((neighbors G v).filter (fun u => b u = true)).card

@[simp] theorem mem_neighbors (G : SimpleGraph V) (v u : V) :
    u ∈ neighbors G v ↔ G.Adj v u := by
  classical
  simp [neighbors]

@[simp] theorem mem_activeVertices (G : SimpleGraph V) (b : V → Bool) (v : V) :
    v ∈ activeVertices G b ↔ Active G b v := by
  classical
  simp [activeVertices]

theorem neighborCount_eq_degree (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    neighborCount G v = G.degree v := by
  classical
  have heq : neighbors G v = G.neighborFinset v := by
    ext u
    simp
  unfold neighborCount
  rw [heq]
  exact G.card_neighborFinset_eq_degree v

theorem observation_le_neighbors (G : SimpleGraph V) (b : V → Bool) (v : V) :
    observation G b v ≤ neighborCount G v := by
  classical
  exact Finset.card_filter_le _ _

theorem inactive_observation (G : SimpleGraph V) (b : V → Bool) (v : V)
    (hv : ¬Active G b v) :
    observation G b v = if b v then neighborCount G v else 0 := by
  classical
  have hsame : ∀ u ∈ neighbors G v, b u = b v := by
    intro u hu
    by_contra hne
    exact hv ⟨u, (mem_neighbors G v u).mp hu, hne⟩
  unfold observation neighborCount
  by_cases hb : b v = true
  · simp only [hb, ↓reduceIte]
    congr 1
    exact Finset.filter_eq_self.mpr (fun u hu => (hsame u hu).trans hb)
  · have hfalse : b v = false := Bool.eq_false_of_not_eq_true hb
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro u hu hbu
    have := (hsame u hu).trans hfalse
    simp [this] at hbu

/-- Every coloring admits a cyclic ordering whose zeros and ones are
contiguous blocks. The ordering is a bijection, not an assumed relabeling. -/
theorem exists_block_order (b : V → Bool) :
    ∃ z : ℕ, ∃ e : V ≃ Fin (Fintype.card V),
      ∀ v, b v = Ring.blockBit z (e v).val := by
  classical
  let p : V → Prop := fun v => b v = false
  let Z := {v // p v}
  let O := {v // ¬p v}
  let e₀ : V ≃ Fin (Fintype.card Z + Fintype.card O) :=
    (Equiv.sumCompl p).symm.trans
      ((Equiv.sumCongr (Fintype.equivFin Z) (Fintype.equivFin O)).trans finSumFinEquiv)
  have hcard : Fintype.card Z + Fintype.card O = Fintype.card V := by
    simpa only [Fintype.card_sum] using Fintype.card_congr (Equiv.sumCompl p)
  let e : V ≃ Fin (Fintype.card V) := e₀.trans (finCongr hcard)
  refine ⟨Fintype.card Z, e, ?_⟩
  intro v
  by_cases hv : p v
  · have hidx : (e v).val = (Fintype.equivFin Z ⟨v, hv⟩).val := by
      simp [e, e₀, Equiv.sumCompl_symm_apply_of_pos hv]
    have hlt : (e v).val < Fintype.card Z := by rw [hidx]; exact (Fintype.equivFin Z ⟨v, hv⟩).isLt
    change b v = false at hv
    simp [Ring.blockBit, hv, not_le.mpr hlt]
  · have hidx : (e v).val = Fintype.card Z + (Fintype.equivFin O ⟨v, hv⟩).val := by
      simp [e, e₀, Equiv.sumCompl_symm_apply_of_neg hv]
    have hge : Fintype.card Z ≤ (e v).val := by rw [hidx]; omega
    have hb : b v = true := Bool.eq_true_of_not_eq_false hv
    simp [Ring.blockBit, hb, hge]

theorem cycle_properties (n : ℕ) (hn : 3 ≤ n) :
    (SimpleGraph.cycleGraph n).Connected ∧ ∀ v, (SimpleGraph.cycleGraph n).degree v = 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  exact Ring.cycleGraph_is_connected_degree_two k

theorem cycle_active_bound (n z : ℕ) (hn : 3 ≤ n) :
    (Finset.univ.filter (fun v : Fin n => ∃ u, (SimpleGraph.cycleGraph n).Adj v u ∧
      Ring.blockBit z u.val ≠ Ring.blockBit z v.val)).card ≤ 4 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  exact Ring.cycleGraph_active_card_le_four k z

/-- A genuine ring on the original agents, together with the adversary's
constant activity guarantee. The cycle isomorphism explicitly preserves
the manuscript's restriction to rings. -/
def IsSparseRing (b : V → Bool) (G : SimpleGraph V) : Prop :=
  Nonempty (G ≃g SimpleGraph.cycleGraph (Fintype.card V)) ∧
    G.Connected ∧ (∀ v, neighborCount G v = 2) ∧ (activeVertices G b).card ≤ 4

/-- For every broadcast vector on at least three agents, the adversary can
choose an actual ring with at most four active agents. -/
theorem exists_sparse_ring (hn : 3 ≤ Fintype.card V) (b : V → Bool) :
    ∃ G : SimpleGraph V, IsSparseRing b G := by
  classical
  obtain ⟨z, e, hbit⟩ := exists_block_order b
  let C := SimpleGraph.cycleGraph (Fintype.card V)
  let G := C.comap e
  let iso : G ≃g C := SimpleGraph.Iso.comap e C
  have hC : C.Connected ∧ ∀ v, C.degree v = 2 := by
    exact cycle_properties (Fintype.card V) hn
  let target : Finset (Fin (Fintype.card V)) := Finset.univ.filter (fun v =>
    ∃ u, C.Adj v u ∧ Ring.blockBit z u.val ≠ Ring.blockBit z v.val)
  have htarget : target.card ≤ 4 := by
    exact cycle_active_bound (Fintype.card V) z hn
  have hsub : (activeVertices G b).image e ⊆ target := by
    intro i hi
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨u, huv, hdiff⟩ := (mem_activeVertices G b v).mp hv
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, e u, huv, ?_⟩
    simpa only [← hbit] using hdiff
  refine ⟨G, ⟨iso⟩, iso.connected_iff.mpr hC.1, ?_, ?_⟩
  · intro v
    rw [neighborCount_eq_degree, ← iso.degree_eq v]
    exact hC.2 (iso v)
  · calc
      (activeVertices G b).card = ((activeVertices G b).image e).card :=
        (Finset.card_image_of_injective _ e.injective).symm
      _ ≤ target.card := Finset.card_le_card hsub
      _ ≤ 4 := htarget

/-- A deterministic choice function for the adversary. No computability
restriction is imposed on the network adversary in the manuscript. -/
noncomputable def chosenGraph (hn : 3 ≤ Fintype.card V) (b : V → Bool) : SimpleGraph V :=
  Classical.choose (exists_sparse_ring hn b)

theorem chosenGraph_spec (hn : 3 ≤ Fintype.card V) (b : V → Bool) :
    IsSparseRing b (chosenGraph hn b) := Classical.choose_spec (exists_sparse_ring hn b)

theorem chosenGraph_is_ring (hn : 3 ≤ Fintype.card V) (b : V → Bool) :
    Nonempty (chosenGraph hn b ≃g SimpleGraph.cycleGraph (Fintype.card V)) :=
  (chosenGraph_spec hn b).1

theorem chosenGraph_connected (hn : 3 ≤ Fintype.card V) (b : V → Bool) :
    (chosenGraph hn b).Connected := (chosenGraph_spec hn b).2.1

theorem chosenGraph_neighborCount (hn : 3 ≤ Fintype.card V) (b : V → Bool) (v : V) :
    neighborCount (chosenGraph hn b) v = 2 := (chosenGraph_spec hn b).2.2.1 v

theorem chosenGraph_active_card (hn : 3 ≤ Fintype.card V) (b : V → Bool) :
    (activeVertices (chosenGraph hn b) b).card ≤ 4 := (chosenGraph_spec hn b).2.2.2

theorem chosenGraph_observation_le_two (hn : 3 ≤ Fintype.card V) (b : V → Bool) (v : V) :
    observation (chosenGraph hn b) b v ≤ 2 := by
  simpa [chosenGraph_neighborCount] using observation_le_neighbors (chosenGraph hn b) b v

theorem chosenGraph_inactive_observation (hn : 3 ≤ Fintype.card V) (b : V → Bool) (v : V)
    (hv : ¬Active (chosenGraph hn b) b v) :
    observation (chosenGraph hn b) b v = if b v then 2 else 0 := by
  simpa [chosenGraph_neighborCount] using inactive_observation (chosenGraph hn b) b v hv

end OneBit.Adversary
