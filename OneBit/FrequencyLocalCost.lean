import OneBit.FrequencyRowBits
import OneBit.RationalCost

/-!
# Polynomial rational solver cost for actual InputFrequency states

These bounds instantiate the bit-cost semantics on every real loop prefix
and on its final normalized solve. Integrality, input height and independence
are derived from the execution, rather than supplied as solver assumptions.
-/
namespace OneBit.FrequencyLocalCost

open OneBit.FrequencyState OneBit.FrequencyLoop OneBit.FrequencyRowBits

/-- The explicit solver polynomial, with the actual population determining
the input coefficient height. -/
def localCostBound (m r n : ℕ) : ℕ :=
  (r * RationalCost.stepNodes m + 256 * (m + 1)^3 + m + m * (2*m+3)) *
    RationalCost.chargeBound (RationalCost.transientBits m (inputBits n)
      (RationalElimination.storedBits m (inputBits n)))

variable {V : Type*} [Fintype V]

theorem configured_solver_cost (input : V → ℕ) (s : Config V) (hs : Valid input s)
    (hrows : IntegerRows s (Fintype.card V)) :
    RationalCost.totalLocalCost s.rows ≤ localCostBound s.m s.r (Fintype.card V) := by
  exact RationalCost.solver_polynomial_cost s.rows (rational_independent input s hs) _
    (fun k j => (input_height s _ hrows k j).1)
    (fun k j => (input_height s _ hrows k j).2)

/-- The final matrix of the actual algorithm satisfies the explicit solver
bound with no independent coefficient-height premise. -/
theorem execute_solver_cost (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (input : V → ℕ) :
    RationalCost.totalLocalCost (InputFrequencyExecution.execute G hG U input).config.rows ≤
      localCostBound (InputFrequencyExecution.execute G hG U input).config.m
        (InputFrequencyExecution.execute G hG U input).config.r (Fintype.card V) := by
  exact configured_solver_cost input _ (InputFrequencyExecution.execute G hG U input).valid
    (execute_integerRows G hG U input)

/-- The same bound applies to every finite loop prefix, so all intermediate
progress-set calls have proved input and operand size bounds. -/
theorem run_prefix_solver_cost (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U fuel : ℕ) (input : V → ℕ) :
    let s := run (InputFrequencyExecution.advance G hG U) fuel (InputFrequencyExecution.initial input U)
    RationalCost.totalLocalCost s.config.rows ≤
      localCostBound s.config.m s.config.r (Fintype.card V) := by
  dsimp only
  apply configured_solver_cost input _
    (run (InputFrequencyExecution.advance G hG U) fuel
      (InputFrequencyExecution.initial input U)).valid
  apply run_integerRows
  exact initial_integerRows input _ _ _

theorem localCostBound_mono {m m' r r' n : ℕ} (hm : m ≤ m') (hr : r ≤ r') :
    localCostBound m r n ≤ localCostBound m' r' n := by
  unfold localCostBound RationalCost.stepNodes RationalCost.chargeBound
    RationalCost.transientBits RationalElimination.storedBits
  gcongr

variable [Nonempty V]

/-- A single explicit polynomial in population and its binary logarithm
bounds the solver work at every reachable configuration. -/
theorem configured_solver_cost_uniform (input : V → ℕ) (s : Config V)
    (hs : Valid input s) (hrows : IntegerRows s (Fintype.card V)) :
    RationalCost.totalLocalCost s.rows ≤
      localCostBound (Fintype.card V) (Fintype.card V) (Fintype.card V) := by
  have hm := classes_le_population input s hs
  have hr := constraint_count_lt input s hs
  exact (configured_solver_cost input s hs hrows).trans
    (localCostBound_mono hm (le_trans hr.le hm))

theorem execute_solver_cost_uniform (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (input : V → ℕ) :
    RationalCost.totalLocalCost (InputFrequencyExecution.execute G hG U input).config.rows ≤
      localCostBound (Fintype.card V) (Fintype.card V) (Fintype.card V) := by
  exact configured_solver_cost_uniform input _ (InputFrequencyExecution.execute G hG U input).valid
    (execute_integerRows G hG U input)

theorem run_prefix_solver_cost_uniform (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U fuel : ℕ) (input : V → ℕ) :
    let s := run (InputFrequencyExecution.advance G hG U) fuel (InputFrequencyExecution.initial input U)
    RationalCost.totalLocalCost s.config.rows ≤
      localCostBound (Fintype.card V) (Fintype.card V) (Fintype.card V) := by
  dsimp only
  apply configured_solver_cost_uniform input _
    (run (InputFrequencyExecution.advance G hG U) fuel
      (InputFrequencyExecution.initial input U)).valid
  apply run_integerRows
  exact initial_integerRows input _ _ _

/-- Conservative rational solver work along the actual guarded loop. Each
visited state is charged one elimination and both output routines, covering
its progress selection or terminal normalization. Stopped loops do not incur
charges for unused fuel. -/
def runSolverCost {input : V → ℕ} (advance : Advance (input := input)) :
    ℕ → Checked input → ℕ
  | 0, s => RationalCost.totalLocalCost s.config.rows
  | fuel + 1, s => RationalCost.totalLocalCost s.config.rows +
      if h : s.config.r + 1 < s.config.m then runSolverCost advance fuel (advance s h) else 0

/-- The number of charged solver calls is at most the number of independent
equations actually added, plus the final solve. -/
theorem runSolverCost_le (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U fuel : ℕ) {input : V → ℕ} (s : Checked input)
    (hrows : IntegerRows s.config (Fintype.card V)) :
    runSolverCost (InputFrequencyExecution.advance G hG U) fuel s ≤
      ((run (InputFrequencyExecution.advance G hG U) fuel s).config.r - s.config.r + 1) *
        localCostBound (Fintype.card V) (Fintype.card V) (Fintype.card V) := by
  induction fuel generalizing s with
  | zero =>
    simpa only [runSolverCost, run, Nat.sub_self, zero_add, one_mul] using
      configured_solver_cost_uniform input s.config s.valid hrows
  | succ fuel ih =>
    have hc := configured_solver_cost_uniform input s.config s.valid hrows
    simp only [runSolverCost, run]
    split_ifs with h
    · have ht := ih (InputFrequencyExecution.advance G hG U s h)
        (advance_integerRows G hG U s h hrows)
      have hr := run_rank_mono (InputFrequencyExecution.advance G hG U)
        (InputFrequencyExecution.advance_rank G hG U) fuel
        (InputFrequencyExecution.advance G hG U s h)
      rw [InputFrequencyExecution.advance_rank] at ht hr
      have hd : (run (InputFrequencyExecution.advance G hG U) fuel
          (InputFrequencyExecution.advance G hG U s h)).config.r - s.config.r + 1 =
          ((run (InputFrequencyExecution.advance G hG U) fuel
            (InputFrequencyExecution.advance G hG U s h)).config.r -
              (s.config.r + 1) + 1) + 1 := by omega
      rw [hd, Nat.add_mul, one_mul]
      omega
    · simpa only [Nat.sub_self, zero_add, one_mul, add_zero] using hc

/-- All rational progress selections and the final exact normalization in
InputFrequency together have a proved explicit polynomial bit-cost bound.
The bound is independent of excess fuel in the supplied population bound U. -/
theorem execute_total_solver_cost (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (input : V → ℕ) :
    runSolverCost (InputFrequencyExecution.advance G hG U) U
      (InputFrequencyExecution.initial input U) ≤
        Fintype.card V * localCostBound (Fintype.card V) (Fintype.card V) (Fintype.card V) := by
  have hh := runSolverCost_le G hG U U (InputFrequencyExecution.initial input U)
    (initial_integerRows input _ _ _)
  have hr := constraint_count_lt input (InputFrequencyExecution.execute G hG U input).config
    (InputFrequencyExecution.execute G hG U input).valid
  have hm := classes_le_population input (InputFrequencyExecution.execute G hG U input).config
    (InputFrequencyExecution.execute G hG U input).valid
  have hcount : (run (InputFrequencyExecution.advance G hG U) U
      (InputFrequencyExecution.initial input U)).config.r -
        (InputFrequencyExecution.initial input U).config.r + 1 ≤ Fintype.card V := by
    change (InputFrequencyExecution.execute G hG U input).config.r - 0 + 1 ≤ _
    omega
  exact hh.trans (Nat.mul_le_mul_right _ hcount)

end OneBit.FrequencyLocalCost
