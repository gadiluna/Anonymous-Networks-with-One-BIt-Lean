import OneBit.RationalPrimitiveBridge
import OneBit.BinaryElimination
import OneBit.FrequencyLocalCost

/-! A closed binary implementation of the local selector and normalized
solver: the primitive correctness and cost interfaces are discharged by
the proved digit algorithms, not assumed of an arithmetic oracle. -/
namespace OneBit.CertifiedLocalSolver

open OneBit.RationalElimination OneBit.RationalCost
open OneBit.RationalPrimitiveBridge

def solve {m r : ℕ} (rows : Fin r → Row m) : BinaryElimination.Result m :=
  BinaryElimination.solve primitive rows

theorem solve_correct {m r : ℕ} (rows : Fin r → Row m) :
    (solve rows).selected = chooseProgressSet rows ∧
      (solve rows).solution = normalizedSolution rows := by
  have h := BinaryElimination.solve_refines primitive primitive_value primitive_cost rows
  exact ⟨h.1, h.2.1⟩

theorem solve_cost {m r : ℕ} (rows : Fin r → Row m) :
    (solve rows).cost ≤ totalLocalCost rows :=
  (BinaryElimination.solve_refines primitive primitive_value primitive_cost rows).2.2

/-- This theorem has no primitive-implementation or bit-cost premise. -/
theorem polynomial_bit_cost {m r : ℕ} (rows : Fin r → Row m)
    (hindep : LinearIndependent ℚ rows) (B : ℕ)
    (hnum : ∀ k i, (rows k i).num.natAbs ≤ 2^B)
    (hden : ∀ k i, (rows k i).den ≤ 2^B) :
    (solve rows).cost ≤
      (r*stepNodes m+256*(m+1)^3+m+m*(2*m+3))*
        chargeBound (transientBits m B (storedBits m B)) :=
  BinaryElimination.solve_polynomial_cost primitive primitive_value primitive_cost rows
    hindep B hnum hden

open OneBit.FrequencyState OneBit.FrequencyLoop

variable {V : Type*} [Fintype V]

/-- The actual protocol's final matrix has a binary implementation with
the exact verified output and a polynomial cost, without extra row premises. -/
theorem execute_binary_solver (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U : ℕ) (input : V → ℕ) :
    let s := InputFrequencyExecution.execute G hG U input
    (solve s.config.rows).selected = chooseProgressSet s.config.rows ∧
      (solve s.config.rows).solution = normalizedSolution s.config.rows ∧
      (solve s.config.rows).cost ≤
        FrequencyLocalCost.localCostBound s.config.m s.config.r (Fintype.card V) := by
  dsimp only
  have hv := solve_correct (InputFrequencyExecution.execute G hG U input).config.rows
  exact ⟨hv.1, hv.2, (solve_cost _).trans
    (FrequencyLocalCost.execute_solver_cost G hG U input)⟩

/-- Actual binary solver costs along the guarded loop, including the final
normalization. No charge is made for unused fuel after the guard is false. -/
def runCost {input : V → ℕ} (advance : Advance (input := input)) :
    ℕ → Checked input → ℕ
  | 0, s => (solve s.config.rows).cost
  | fuel+1, s => (solve s.config.rows).cost +
      if h : s.config.r + 1 < s.config.m then runCost advance fuel (advance s h) else 0

theorem runCost_le {input : V → ℕ} (advance : Advance (input := input))
    (fuel : ℕ) (s : Checked input) :
    runCost advance fuel s ≤ FrequencyLocalCost.runSolverCost advance fuel s := by
  induction fuel generalizing s with
  | zero => exact solve_cost _
  | succ fuel ih =>
    have hs := solve_cost s.config.rows
    simp only [runCost, FrequencyLocalCost.runSolverCost]
    split_ifs with h
    · exact Nat.add_le_add hs (ih (advance s h))
    · exact Nat.add_le_add_right hs 0

/-- Polynomial binary arithmetic work for all selector calls and the final
solve on the actual InputFrequency execution. -/
theorem execute_total_binary_solver_cost [Nonempty V]
    (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected) (U : ℕ) (input : V → ℕ) :
    runCost (InputFrequencyExecution.advance G hG U) U
      (InputFrequencyExecution.initial input U) ≤
        Fintype.card V * FrequencyLocalCost.localCostBound
          (Fintype.card V) (Fintype.card V) (Fintype.card V) :=
  (runCost_le _ _ _).trans (FrequencyLocalCost.execute_total_solver_cost G hG U input)

end OneBit.CertifiedLocalSolver
