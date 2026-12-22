import Kernel.Proofs.ProcessSwitchStepFp
import Kernel.Proofs.UserFaultLeafLoadInstall

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch.AfterTrap
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Registry.PC.Journal (kept)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

abbrev InstallInner (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => ((AfterFx.StartDetail w e sig k a c o ∧ ¬ Resume.Pending (raiseSignal (sig k) a)) ∨
      (SlotModel.Trap.Checked w e sig k a c o ∧ RunControl a)) ∧
    Frame kept a.cpu.external c.cpu.external ∧ RunMac.BeforeStore e (raiseSignal (sig k) a)

abbrev InstallTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  Registry.PC.protect (InstallInner w e sig)

def FaultInstallTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k x y o => InstallTick w e sig k x y o ∧ RunGuardCold.FaultInstallEffect e sig k x y o

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {x y : PlatformState} {o : StepObs}

theorem FaultInstallTick.phys (hit : FaultInstallTick w e sig k x y o) :
    RunGuardCold.FaultInstallTick w e sig k x y o := by
  refine ⟨⟨⟨?_,hit.1.1.2⟩,hit.1.2⟩,hit.2⟩
  exact hit.1.1.1.imp (fun h => ⟨h.1.detail,h.2⟩) id

theorem FaultInstallTick.simd (hit : FaultInstallTick w e sig k x y o)
    (edge : Edge e sig k x y o) : Simd x y := by
  rcases hit.1.1.1 with ⟨step,_⟩ | ⟨step,_⟩
  · exact step.simd edge
  exact step.simd

section
open Lean Elab Command

private def replay (roots : List Name) : CoreM Unit := do
  let dst := `Kernel.Proofs.Direct.ProcessSwitch.AfterTrap
  let fault := `Kernel.Proofs.Direct.SlotModel.FaultDispatch
  let cold := `Kernel.Proofs.Direct.RunGuardCold
  let schedule := `Kernel.Proofs.Direct.Schedule
  let rename := fun (n : Name) =>
    if (``Schedule.StartDetail).isPrefixOf n then
      n.replacePrefix schedule `Kernel.Proofs.Direct.ProcessSwitch.AfterFx
    else if (``Schedule.StartOp).isPrefixOf n then
      n.replacePrefix schedule `Kernel.Proofs.Direct.ProcessSwitch.AfterFx
    else if fault.isPrefixOf n then n.replacePrefix fault dst
    else if cold.isPrefixOf n then n.replacePrefix cold dst
    else n
  for name in roots do
    let env ← getEnv
    let some (.thmInfo th) := env.find? name | throwError "Missing fault installation proof {name}"
    let rewrite := fun (e : Expr) => e.replace fun
      | .const n us =>
        let r := rename n
        if r != n && env.contains r then some (.const r us) else none
      | _ => none
    let type := rewrite th.type
    if type == th.type then throwError "Expected a physical install tick in {name}"
    addDecl (.thmDecl { name := rename name, type, value := rewrite th.value, levelParams := th.levelParams })

run_cmd liftCoreM (replay [
  ``RunGuardCold.installNormal,
  ``RunGuardCold.installPauses,
  ``RunGuardCold.followInstall,
  ``SlotModel.FaultDispatch.installPausesAt,
  ``SlotModel.FaultDispatch.fxRetPhys,
  ``SlotModel.FaultDispatch.nullTrapPhys,
  ``SlotModel.FaultDispatch.baseTrapPhys,
  ``SlotModel.FaultDispatch.currentPhys,
  ``SlotModel.FaultDispatch.installMx,
  ``SlotModel.FaultDispatch.segCallPhys,
  ``SlotModel.FaultDispatch.nullsPhys,
  ``SlotModel.FaultDispatch.basesPhys,
  ``SlotModel.FaultDispatch.retCurrentPhys,
  ``SlotModel.FaultDispatch.segsPhys])

end
end Kernel.Proofs.Direct.ProcessSwitch.AfterTrap
