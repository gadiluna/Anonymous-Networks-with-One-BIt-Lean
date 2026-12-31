import OneBit.ExecutionLowerBound
import OneBit.HistoryRun

/-!
# Arbitrary deterministic state machines are covered by history algorithms

`Machine.State` is an arbitrary type in an arbitrary universe. It need
not be finite, countable, decidable, or equipped with any memory bound.
Replaying a finite observation history recovers precisely the machine's
state. The adapter below therefore does not restrict algorithms to a
bounded-memory or history-as-state implementation.
-/

namespace OneBit.StateMachine

universe u v

/-- A deterministic machine on degree-two networks. `Fin 3` gives the
number of one-bits received; the number of zero-bits is two minus it. -/
structure Machine (M : ℕ) where
  State : Type u
  init : Fin (M + 1) → Bool → State
  send : ℕ → State → Bool
  next : ℕ → State → Fin 3 → State
  output : ℕ → State → Finset (Fin (M + 1))

variable {M : ℕ}

/-- Recover state from the input, leader flag, and finite observation history. -/
def replay (A : Machine.{u} M) (input : Fin (M + 1)) (leader : Bool) :
    (t : ℕ) → (Fin t → Fin 3) → A.State
  | 0, _ => A.init input leader
  | t + 1, h => A.next t (replay A input leader t (fun i => h i.castSucc)) (h (Fin.last t))

@[simp] theorem replay_zero (A : Machine.{u} M) (input : Fin (M + 1)) (leader : Bool)
    (h : Fin 0 → Fin 3) : replay A input leader 0 h = A.init input leader := rfl

/-- Replaying one more received observation is exactly a local transition. -/
@[simp] theorem replay_snoc (A : Machine.{u} M) (input : Fin (M + 1)) (leader : Bool)
    (t : ℕ) (h : Fin t → Fin 3) (o : Fin 3) :
    replay A input leader (t + 1) (Fin.snoc h o) = A.next t (replay A input leader t h) o := by
  simp only [replay, Fin.snoc_castSucc, Fin.snoc_last]

/-- History-based representation of any deterministic machine. -/
def toAlgorithm (A : Machine.{u} M) : ExecutionLowerBound.Algorithm M where
  send t input leader h := A.send t (replay A input leader t h)
  output t input leader h := A.output t (replay A input leader t h)

@[simp] theorem toAlgorithm_send (A : Machine.{u} M) (t : ℕ)
    (input : Fin (M + 1)) (leader : Bool) (h : Fin t → Fin 3) :
    (toAlgorithm A).send t input leader h = A.send t (replay A input leader t h) := rfl

@[simp] theorem toAlgorithm_output (A : Machine.{u} M) (t : ℕ)
    (input : Fin (M + 1)) (leader : Bool) (h : Fin t → Fin 3) :
    (toAlgorithm A).output t input leader h = A.output t (replay A input leader t h) := rfl

variable {V : Type v}

/-- The machine's actual simultaneous execution against any observation oracle.
At each step all sends use the old states before any state is updated. -/
def runStates (A : Machine.{u} M) (input : V → Fin (M + 1)) (leader : V → Bool)
    (observe : (V → Bool) → V → Fin 3) : ℕ → V → A.State
  | 0, v => A.init (input v) (leader v)
  | t + 1, v => A.next t (runStates A input leader observe t v)
      (observe (fun w => A.send t (runStates A input leader observe t w)) v)

/-- Local sends in the history representation. -/
def historySend (A : Machine.{u} M) (input : V → Fin (M + 1)) (leader : V → Bool)
    (t : ℕ) (v : V) (h : Fin t → Fin 3) : Bool :=
  (toAlgorithm A).send t (input v) (leader v) h

/-- Exact operational agreement: replaying the generated history yields the
state reached by simultaneous execution, for every time and every agent. -/
theorem replay_history_eq_runStates (A : Machine.{u} M)
    (input : V → Fin (M + 1)) (leader : V → Bool)
    (observe : (V → Bool) → V → Fin 3) (t : ℕ) (v : V) :
    replay A (input v) (leader v) t
      (HistoryRun.run (historySend A input leader) observe t v) =
      runStates A input leader observe t v := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih =>
      rw [HistoryRun.run, replay_snoc]
      have hbits :
          (fun w => historySend A input leader t w
            (HistoryRun.run (historySend A input leader) observe t w)) =
          (fun w => A.send t (runStates A input leader observe t w)) := by
        funext w
        exact congrArg (A.send t) (ih w)
      rw [ih v, hbits]
      rfl

/-- The outgoing vector used by the history execution is the actual machine
broadcast vector at the same time. -/
theorem broadcasts_match (A : Machine.{u} M)
    (input : V → Fin (M + 1)) (leader : V → Bool)
    (observe : (V → Bool) → V → Fin 3) (t : ℕ) :
    HistoryRun.bits (historySend A input leader) observe t =
      fun v => A.send t (runStates A input leader observe t v) := by
  funext v
  exact congrArg (A.send t) (replay_history_eq_runStates A input leader observe t v)

/-- Outputs in the lower-bound history model are exactly the state machine's
outputs in its genuine simultaneous execution. -/
theorem outputs_match (A : Machine.{u} M)
    (input : V → Fin (M + 1)) (leader : V → Bool)
    (observe : (V → Bool) → V → Fin 3) (t : ℕ) (v : V) :
    (toAlgorithm A).output t (input v) (leader v)
      (HistoryRun.run (historySend A input leader) observe t v) =
      A.output t (runStates A input leader observe t v) := by
  exact congrArg (A.output t) (replay_history_eq_runStates A input leader observe t v)

/-- The actual state-machine execution on the adversary's selected input
population, with its one leader and degree-two observation oracle. -/
noncomputable def execStates {m : ℕ} (A : Machine.{u} M) (hm : 2 ≤ m)
    (S : ExecutionLowerBound.Selection M m) : ℕ → ExecutionLowerBound.Population S → A.State :=
  runStates A (ExecutionLowerBound.vertexInput S) ExecutionLowerBound.leaderFlag
    (ExecutionLowerBound.ringObservation (ExecutionLowerBound.population_at_least_three hm S))

/-- Direct bridge from the lower-bound execution's output to the arbitrary
machine's operational state. -/
theorem execOutputs_match {m : ℕ} (A : Machine.{u} M) (hm : 2 ≤ m)
    (S : ExecutionLowerBound.Selection M m) (t : ℕ) (v : ExecutionLowerBound.Population S) :
    (toAlgorithm A).output t (ExecutionLowerBound.vertexInput S v)
      (ExecutionLowerBound.leaderFlag v)
      (ExecutionLowerBound.execHistory (toAlgorithm A) hm S t v) =
      A.output t (execStates A hm S t v) := by
  exact outputs_match A (ExecutionLowerBound.vertexInput S) ExecutionLowerBound.leaderFlag
    (ExecutionLowerBound.ringObservation (ExecutionLowerBound.population_at_least_three hm S)) t v

/-- The original counting interface may supply both zero- and one-message
counts. Its state space is still arbitrary. -/
structure CountingMachine (M : ℕ) where
  State : Type u
  init : Fin (M + 1) → Bool → State
  send : ℕ → State → Bool
  next : ℕ → State → ℕ → ℕ → State
  output : ℕ → State → Finset (Fin (M + 1))

/-- Restrict an arbitrary broadcast-counting machine to degree-two rounds.
Every actual ring observation is represented, including one zero and one one. -/
def onRings (A : CountingMachine.{u} M) : Machine.{u} M where
  State := A.State
  init := A.init
  send := A.send
  next t s o := A.next t s (2 - o.val) o.val
  output := A.output

@[simp] theorem onRings_transition (A : CountingMachine.{u} M)
    (t : ℕ) (s : A.State) (o : Fin 3) :
    (onRings A).next t s o = A.next t s (2 - o.val) o.val := rfl

section ActualCounts

variable [Fintype V]

/-- The actual number of neighboring agents sending zero. -/
noncomputable def zeroObservation (G : SimpleGraph V) (bits : V → Bool) (v : V) : ℕ := by
  classical
  exact ((Adversary.neighbors G v).filter (fun w => bits w = false)).card

/-- Every neighbor sends exactly one of the two Boolean symbols, so zero
and one observations partition the entire neighbor set. -/
theorem zeroObservation_add_observation (G : SimpleGraph V) (bits : V → Bool) (v : V) :
    zeroObservation G bits v + Adversary.observation G bits v =
      Adversary.neighborCount G v := by
  classical
  have h := Finset.card_filter_add_card_filter_not
    (s := Adversary.neighbors G v) (fun w => bits w = true)
  have h' : Adversary.observation G bits v + zeroObservation G bits v =
      Adversary.neighborCount G v := by
    simpa [Adversary.observation, zeroObservation, Adversary.neighborCount] using h
  omega

theorem zeroObservation_eq_sub (G : SimpleGraph V) (bits : V → Bool) (v : V) :
    zeroObservation G bits v =
      Adversary.neighborCount G v - Adversary.observation G bits v := by
  have h := zeroObservation_add_observation G bits v
  omega

/-- In the chosen ring the omitted zero-count is recovered exactly as
two minus the observed one-count. -/
theorem chosenGraph_zeroObservation (hn : 3 ≤ Fintype.card V) (bits : V → Bool) (v : V) :
    zeroObservation (Adversary.chosenGraph hn bits) bits v =
      2 - Adversary.observation (Adversary.chosenGraph hn bits) bits v := by
  rw [zeroObservation_eq_sub, Adversary.chosenGraph_neighborCount]

/-- The adapted transition receives exactly the two counts that the
original machine receives from the actual chosen communication graph. -/
theorem onRings_actual_transition (A : CountingMachine.{u} M)
    (hn : 3 ≤ Fintype.card V) (bits : V → Bool) (v : V) (t : ℕ) (s : A.State) :
    (onRings A).next t s (ExecutionLowerBound.ringObservation hn bits v) =
      A.next t s (zeroObservation (Adversary.chosenGraph hn bits) bits v)
        (Adversary.observation (Adversary.chosenGraph hn bits) bits v) := by
  rw [chosenGraph_zeroObservation]
  rfl

end ActualCounts

end OneBit.StateMachine
