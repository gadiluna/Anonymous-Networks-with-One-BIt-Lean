import Mathlib

/-!
# Counting is impossible with ordinary beeping on anonymous cliques

An agent either beeps or listens. A listener learns whether any neighbor
beeped. A sender receives no observation. Agents may use arbitrary memory,
the round number, their leader flag and a shared population upper bound.
They receive neither degrees nor the population size.
-/

namespace OneBit.Beeping

universe u

/-- Local code shared by all agents. The initial arguments are the common
upper bound and the local leader flag. A silent round returns some false
to a listener. A beeping agent receives none. -/
structure Machine where
  State : Type u
  initial : ℕ → Bool → State
  beep : ℕ → State → Bool
  update : ℕ → State → Option Bool → State
  output : ℕ → State → ℕ

variable {V : Type} [DecidableEq V]

def role (leader v : V) : Bool := decide (v = leader)

theorem unique_leader (leader : V) : ∃! v, role leader v = true := by
  exact ⟨leader, by simp [role], fun v hv => by simpa [role] using hv⟩

open scoped Classical in
/-- The receive rule uses the actual edges of the communication graph. -/
noncomputable def observation (G : SimpleGraph V) (b : V → Bool) (v : V) : Option Bool :=
  if b v then none else some (decide (∃ w, G.Adj w v ∧ b w = true))

/-- Synchronous execution on a fixed graph, with the old states determining
all broadcasts before any of the states change. -/
noncomputable def run (A : Machine) (U : ℕ) (G : SimpleGraph V) (leader : V) :
    ℕ → V → A.State
  | 0 => fun v => A.initial U (role leader v)
  | t + 1 => fun v =>
      let s := run A U G leader t
      A.update t (s v) (observation G (fun w => A.beep t (s w)) v)

open scoped Classical in
omit [DecidableEq V] in
/-- For every broadcast assignment on a clique, a listener may equivalently
check the entire population since its own broadcast is silent. -/
theorem clique_observation (b : V → Bool) (v : V) :
    observation ⊤ b v = if b v then none else some (decide (∃ w, b w = true)) := by
  by_cases hv : b v = true
  · simp [observation, hv]
  · have h : (∃ w, (⊤ : SimpleGraph V).Adj w v ∧ b w = true) ↔ ∃ w, b w = true := by
      constructor
      · rintro ⟨w, _, hw⟩
        exact ⟨w, hw⟩
      · rintro ⟨w, hw⟩
        refine ⟨w, (SimpleGraph.top_adj w v).mpr ?_, hw⟩
        intro he
        exact hv (he ▸ hw)
    rw [observation, if_neg hv, if_neg hv]
    exact congrArg some (decide_eq_decide.mpr h)

/-- If broadcasts depend only on the role, one follower suffices to realize
both possible roles. Multiplicities cannot affect the observation. -/
theorem role_observation (leader follower : V) (hne : follower ≠ leader)
    (b : Bool → Bool) (v : V) :
    observation ⊤ (fun w => b (role leader w)) v =
      if b (role leader v) then none else some (b true || b false) := by
  classical
  have h : (∃ w, b (role leader w) = true) ↔ (b true || b false) = true := by
    rw [Bool.or_eq_true]
    constructor
    · rintro ⟨w, hw⟩
      cases hr : role leader w
      · right
        exact hr ▸ hw
      · left
        exact hr ▸ hw
    · rintro (hb | hb)
      · exact ⟨leader, by simpa [role] using hb⟩
      · exact ⟨follower, by simpa [role, hne] using hb⟩
  rw [clique_observation]
  have hd : decide (∃ w, b (role leader w) = true) = (b true || b false) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact h
  rw [hd]

/-- A pair of states indexed by the two roles. Its evolution is independent
of the population size. -/
def roleRun (A : Machine) (U : ℕ) : ℕ → Bool → A.State
  | 0 => A.initial U
  | t + 1 => fun r =>
      let s := roleRun A U t
      let b := fun i => A.beep t (s i)
      A.update t (s r) (if b r then none else some (b true || b false))

/-- All followers remain synchronized. Both their state and the leader's
state agree with the corresponding entry of the same two-role execution. -/
theorem clique_run (A : Machine) (U : ℕ) (leader follower : V)
    (hne : follower ≠ leader) (t : ℕ) (v : V) :
    run A U ⊤ leader t v = roleRun A U t (role leader v) := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih =>
    have hs : run A U ⊤ leader t = fun w => roleRun A U t (role leader w) := funext ih
    simp only [run, hs, roleRun]
    rw [role_observation leader follower hne (fun i => A.beep t (roleRun A U t i)) v]

/-- With the same common bound, the leader outputs on the three- and
four-vertex cliques agree at every time, including time zero. -/
theorem leader_outputs_equal (A : Machine) (U t : ℕ) :
    A.output t (run A U ⊤ (0 : Fin 3) t 0) = A.output t (run A U ⊤ (0 : Fin 4) t 0) := by
  rw [clique_run A U 0 (1 : Fin 3) (by decide), clique_run A U 0 (1 : Fin 4) (by decide)]
  simp [role]

/-- Even eventual correct output, without any requirement to halt. -/
def countsClique (A : Machine) (U : ℕ) [Fintype V] (leader : V) : Prop :=
  ∃ T : ℕ, ∀ t ≥ T, ∀ v, A.output t (run A U ⊤ leader t v) = Fintype.card V

/-- Both witnesses are admissible with the same bound U ≥ 4. Their sizes
would force different leader outputs after both stabilization times. -/
theorem counting_impossible (A : Machine) (U : ℕ) (hU : 4 ≤ U) :
    ¬ (∀ (W : Type) [Fintype W] [DecidableEq W] (leader : W),
      Fintype.card W ≤ U → (⊤ : SimpleGraph W).Connected →
      (∃! v, role leader v = true) → countsClique A U leader) := by
  intro h
  obtain ⟨T, h3⟩ := h (Fin 3) 0 (by simp; omega) SimpleGraph.connected_top (unique_leader 0)
  obtain ⟨S, h4⟩ := h (Fin 4) 0 (by simpa using hU) SimpleGraph.connected_top (unique_leader 0)
  have he := leader_outputs_equal A U (max T S)
  rw [h3 _ (le_max_left _ _) 0, h4 _ (le_max_right _ _) 0] at he
  simp at he

end OneBit.Beeping
