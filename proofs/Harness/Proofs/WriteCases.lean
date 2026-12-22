import Harness.Proofs.FamilyChoice
import Harness.Spec.Service.Observable
import Lean

set_option autoImplicit false
set_option maxRecDepth 2048
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.WriteCases
open Harness.Spec.Headline
open JobChannel (Bytes)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf

open Lean Meta Elab Term in
elab "writesByKey%" : term => do
  let some body ← delta? (Lean.mkConst ``AuthorizedWrites)
    | throwError "expected the service write definition"
  let deployment := Lean.mkConst ``Harness.Proofs.selectedDeployment
  let writes := (mkApp body deployment).headBeta
  let lookup := mkApp (Lean.mkConst ``Main.bootKey) deployment
  withLocalDeclD `boot (← inferType lookup) fun boot =>
    mkLambdaFVars #[boot] (writes.replace fun e => if e == lookup then some boot else none)

def classified : (KernelRun → Nat → Option Bytes) → KernelRun → Nat → Nat → Prop :=
  writesByKey%

theorem classified_eq : AuthorizedWrites = classified Main.bootKey :=
  Eq.refl AuthorizedWrites

end Harness.Proofs.WriteCases
