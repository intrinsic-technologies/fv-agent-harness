import Kernel.Proofs.UserCopyOtherOpcode
import Kernel.Proofs.UserCopyOtherReplay
import Kernel.Proofs.UserFaultLeafLand
import Kernel.Proofs.UserFaultLeafDispatch

namespace Kernel.Proofs.Direct.CopyGuard
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open SlotModel SlotModel.TrapLanding
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

def FaultLandSite (pc : Addr) (op : Form) : Prop :=
  Debug.Logged.Site pc op ∧ Away pc

theorem markFaultLand {pc : Addr} {op : Form} (site : Debug.Logged.Site pc op)
    (other : (((pc == 0x205b90 || pc == 0x208280) || pc == 0x205970) || pc == 0x205db0) = false) :
    FaultLandSite pc op := by
  refine ⟨site,?_,?_,?_,?_⟩ <;> intro hit <;> subst pc <;> revert other <;> decide

end Kernel.Proofs.Direct.CopyGuard

set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

namespace Kernel.Proofs.CopyReplay
open Lean Elab Command
open Kernel.Proofs.Direct.CopyGuard
open Kernel.Proofs.Registry.PC.FaultLeaf
set_option autoImplicit false

run_cmd liftCoreM do
  let rules := otherRules.insert ``LandSite ``FaultLandSite
  let rules := rules.insert ``landMark ``markFaultLand
  let s : Substitution := ⟨`Kernel.Proofs.CopyFault, rules.insert ``skipCopy ``testOfFirst⟩
  run s #[``Landing]
  for n in #[``Land.SlotModel.TrapLanding.Debug.Logged.push,
             ``Land.SlotModel.TrapLanding.Protection.push,
             ``Land.SlotModel.TrapLanding.Protection.number] do
    let env ← getEnv
    let some (.thmInfo d) := env.find? n | throwError "Expected a landing theorem at {n}"
    let proof := d.value.replace fun t =>
      match t with
      | .letE _ _ val body _ => if val.isAppOf ``skipCopy then some (body.instantiate1 val) else none
      | _ => none
    addDecl (.thmDecl { name := s.dest ++ n, levelParams := d.levelParams,
                        type := s.apply env d.type, value := s.apply env proof })
  run s #[``Land.SlotModel.TrapLanding.Protection.user,
          ``Dispatch.SlotModel.FaultDispatch.Journal.dispatch]
end Kernel.Proofs.CopyReplay
