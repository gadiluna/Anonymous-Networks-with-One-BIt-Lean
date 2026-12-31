import OneBit
import Lean.Util.CollectAxioms

/-! Audit every theorem in this development, including intermediate results.
The check fails if any theorem transitively depends on an axiom outside the allowlist. -/
open Lean in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut seen : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if (`OneBit).isPrefixOf n && (ci matches .axiomInfo _) then
      throwError "unexpected axiom declaration {n}"
    if (`OneBit).isPrefixOf n && ci.isTheorem then
      count := count + 1
      for ax in ← collectAxioms n do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "{n} depends on unexpected axiom {ax}"
        unless seen.contains ax do seen := seen.push ax
  if count == 0 then throwError "no OneBit declarations found"
  logInfo m!"Audited {count} theorems in OneBit including generated statements. Transitive axioms: {seen.qsort Name.quickLt}"

