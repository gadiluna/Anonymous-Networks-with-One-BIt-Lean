import Mathlib

/-!
# Causal finite histories of a synchronous deterministic execution

At time `t`, each agent sends a function of its first `t` observations.
The observation oracle sees the current vector of broadcasts. The run
records the resulting observation and preserves all earlier entries.
-/

namespace OneBit.HistoryRun

variable {V : Type*}

/-- Execute `t` synchronous rounds and retain the observations at every agent. -/
def run
    (send : (t : ℕ) → V → (Fin t → Fin 3) → Bool)
    (observe : (V → Bool) → V → Fin 3) : (t : ℕ) → V → Fin t → Fin 3
  | 0, _ => Fin.elim0
  | t + 1, v => Fin.snoc (run send observe t v)
      (observe (fun w => send t w (run send observe t w)) v)

/-- The actual broadcast vector in round `t`. -/
def bits
    (send : (t : ℕ) → V → (Fin t → Fin 3) → Bool)
    (observe : (V → Bool) → V → Fin 3) (t : ℕ) (v : V) : Bool :=
  send t v (run send observe t v)

/-- The actual observation vector in round `t`. -/
def obs
    (send : (t : ℕ) → V → (Fin t → Fin 3) → Bool)
    (observe : (V → Bool) → V → Fin 3) (t : ℕ) (v : V) : Fin 3 :=
  observe (bits send observe t) v

/-- Every stored history entry is the observation that occurred in its round. -/
theorem run_history
    (send : (t : ℕ) → V → (Fin t → Fin 3) → Bool)
    (observe : (V → Bool) → V → Fin 3) :
    ∀ (t : ℕ) (v : V) (k : Fin t),
      run send observe t v k = observe (bits send observe k.val) v := by
  intro t
  induction t with
  | zero => intro v k; exact Fin.elim0 k
  | succ t ih =>
    intro v k
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simp only [run, Fin.snoc_last, Fin.val_last]
      rfl
    · simpa only [run, Fin.snoc_castSucc, Fin.val_castSucc] using ih v j

/-- Prefixes of longer executions are exactly the corresponding earlier
executions; this is the bookkeeping needed for deterministic replay. -/
theorem «prefix»
    (send : (t : ℕ) → V → (Fin t → Fin 3) → Bool)
    (observe : (V → Bool) → V → Fin 3) {t T : ℕ} (h : t < T) (v : V) :
    (fun k : Fin t => run send observe T v ⟨k.val, lt_trans k.isLt h⟩) =
      run send observe t v := by
  funext k
  rw [run_history, run_history]

/-- The same prefix identity includes the endpoint `t=T`. -/
theorem prefix_le
    (send : (t : ℕ) → V → (Fin t → Fin 3) → Bool)
    (observe : (V → Bool) → V → Fin 3) {t T : ℕ} (h : t ≤ T) (v : V) :
    (fun k : Fin t => run send observe T v ⟨k.val, lt_of_lt_of_le k.isLt h⟩) =
      run send observe t v := by
  funext k
  rw [run_history, run_history]

end OneBit.HistoryRun
