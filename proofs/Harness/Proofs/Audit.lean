import Lean
import Kernel.Proofs.Guarantees
import Harness.Proofs.Guarantees
import Harness.Proofs.Guarantees.ApiTokenFile

set_option autoImplicit false
open Lean
set_option maxHeartbeats 300000000 in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let harnessRoots := #[`Harness.Spec, `Harness.Proofs]
  let mut harnessTheorems : Nat := 0
  let mut kernelTheorems : Nat := 0
  for mod in env.header.moduleNames do
    let isKernel := (`Kernel.Proofs).isPrefixOf mod
    let isHarness := harnessRoots.any (fun r => mod == r || r.isPrefixOf mod)
    unless isKernel || isHarness do continue
    let some i := env.getModuleIdx? mod | throwError "missing module {mod}"
    for c in env.header.moduleData[i]!.constants do
      if let .axiomInfo a := c then
        throwError "unexpected axiom {a.name} in {mod}"
      unless c.isTheorem do continue
      if isKernel then kernelTheorems := kernelTheorems + 1
      else harnessTheorems := harnessTheorems + 1
      let used ← collectAxioms c.name
      if used.any (fun a => !allowed.contains a) then
        throwError "{c.name} depends on {used}"
  if harnessTheorems == 0 then throwError "empty harness proof audit"
  if kernelTheorems == 0 then throwError "empty kernel proof audit"
  logInfo m!"HARNESS-AUDIT kernel={kernelTheorems} harness={harnessTheorems} (axioms: propext, Classical.choice, Quot.sound only)"
