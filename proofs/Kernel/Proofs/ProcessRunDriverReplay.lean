import Kernel.Proofs.AssemblyDriverCheckedRule
import Kernel.Proofs.ProcessRunKillEarly

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.DriverReplay
open Lean Elab Command

private def history := `Kernel.Proofs.Direct.SlotModel.SysTransition.History
private def driver := `Kernel.Proofs.Direct.SlotModel.SysTransition.Driver
private def checked := `Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Checked

def replayIn (env : Environment) (src tgt : Name) (e : Expr) : Expr :=
  let check := fun val => mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) val
  let stores := e.replace fun t =>
    if t.isAppOfArity ``Kernel.Proofs.Direct.SlotModel.SysTransition.History.stamp 5 then
      some (mkApp (mkAppN (mkConst ``Kernel.Proofs.Direct.NetRun.Pid.stamp) t.getAppArgs)
        (check (mkConst ``Bool.false)))
    else if t.isAppOfArity
        ``Kernel.Proofs.Direct.SlotModel.SysTransition.History.LoaderBoundary.protectedConst 6 then
      some (mkApp (mkAppN
        (mkConst ``Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.LoaderBoundary.protectedConst)
        t.getAppArgs) (check (mkConst ``Bool.true)))
    else none
  stores.replace fun t =>
    match t with
    | .const n us =>
      if n == ``Kernel.Proofs.Direct.SlotModel.SysTransition.History.Site then
        some (mkConst ``Kernel.Proofs.Direct.NetRun.Pid.Checked)
      else if history.isPrefixOf n then
        let dst := n.replacePrefix history checked
        let base := n.replacePrefix history driver
        let own := n.replacePrefix history tgt
        if env.contains dst then some (.const dst us)
        else if env.contains base then some (.const base us)
        else if env.contains own then some (.const own us) else none
      else if src.isPrefixOf n then
        let dst := n.replacePrefix src tgt
        if env.contains dst then some (.const dst us) else none
      else none
    | _ => none

elab "slot_driver_checked_in " src:ident tgt:ident id:ident : command => do
  let env ← getEnv
  let srcName := src.getId
  let tgtName := tgt.getId
  let source := srcName ++ id.getId
  let name := tgtName ++ id.getId
  let some (.thmInfo d) := env.find? source | throwError "Expected a theorem at {source}"
  let type := replayIn env srcName tgtName d.type
  let value := replayIn env srcName tgtName d.value
  liftCoreM (addDecl (.thmDecl { name, type, value, levelParams := d.levelParams }))

end Kernel.Proofs.Direct.SlotModel.ProcessRun.DriverReplay

slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessKill
  Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked kill_enter
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessKill
  Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked kill_signal
