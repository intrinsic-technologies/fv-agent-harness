import Kernel.Proofs.RunGuardPhysicalScan
import Kernel.Proofs.ScheduleRunRetryResume
import Kernel.Proofs.SysTransitionRetryReturn

namespace Kernel.Proofs.Direct.RunGuardCold
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

scan_journal Kernel.Proofs.Direct.SlotModel.FaultDispatch.retryApproachCert
scan_journal Kernel.Proofs.Direct.SlotModel.Schedule.retry_checked
scan_journal Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.Schedule.retry_resume

open Lean Elab Command in
run_cmd do
  let source := `Kernel.Proofs.Direct.SlotModel.SysTransition
  let target := `Kernel.Proofs.Direct.RunGuardCold.ScanLog.Restore
  let journal := `Kernel.Proofs.Registry.PC.Journal
  let scan := `Kernel.Proofs.Direct.RunGuardCold.ScanLog
  let miss := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.false)
  for key in [`restore_skip, `restore_fall, `restore_load, `restore_tail, `restore_cert] do
    let env ← getEnv
    let some (.thmInfo th) := env.find? (source ++ key) | throwError "Missing restore proof {key}"
    let widen := fun (e : Expr) => e.replace fun t =>
      if t.isAppOfArity ``Registry.PC.Mx.mark 5 then
        let args := t.getAppArgs
        some (mkApp4 (mkConst ``ScanLog.stamp) args[0]! args[1]! t miss)
      else if t.isAppOfArity ``Registry.PC.Site 1 && t.appArg!.isConstOf ``Registry.PC.Mx.Fixed then
        some (mkConst ``ScanLog.Mark)
      else match t with
        | .const n us =>
          let dst := if journal.isPrefixOf n then n.replacePrefix journal scan
            else n.replacePrefix source target
          if dst != n && env.contains dst then some (.const dst us) else none
        | _ => none
    let type := widen th.type
    if type == th.type then throwError "Expected a scheduler journal in {key}"
    liftCoreM (addDecl (.thmDecl {
      name := target ++ key
      type := type
      value := widen th.value
      levelParams := th.levelParams }))

end Kernel.Proofs.Direct.RunGuardCold
