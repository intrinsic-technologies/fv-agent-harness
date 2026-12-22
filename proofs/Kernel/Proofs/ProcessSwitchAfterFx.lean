import Kernel.Proofs.ScheduleRunParkInstallReplay

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch.AfterFx
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open RunGuardCold
open Schedule (StartCheck Control BaseAt NullAt Switched Recorded)
open Kernel.Proofs.Direct.PrepJoin.Seg (DataReg)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option pp.structureInstances false

inductive StartOp (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (b c : PlatformState) (o : StepObs) : Prop where
  | kernel (step : SlotModel.KernelChecked w e sig k b c o)
  | base {gs : Bool} {v : Addr} (step : Control w e sig k b c o) (loc : BaseAt b gs v)
  | null {d : DataReg} (step : Control w e sig k b c o) (loc : NullAt b d)
  | switched {i : Option (Fin 16)} (act : Switched w e sig k b c o i)

structure StartDetail (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (b c : PlatformState) (o : StepObs) : Prop extends StartCheck w e sig k b c o where
  instruction : StartOp w e sig k b c o

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k n : Nat} {b c : PlatformState} {o : StepObs} {R : Resume.Post}

theorem StartDetail.detail (step : StartDetail w e sig k b c o) :
    Schedule.StartDetail w e sig k b c o := by
  refine ⟨step.toStartCheck,?_⟩
  cases step.instruction with
  | kernel h => exact .kernel h
  | base h loc => exact .base h loc
  | null h loc => exact .null h loc
  | switched h => exact .switched h

theorem StartDetail.kernel (h : SlotModel.KernelChecked w e sig k b c o) :
    StartDetail w e sig k b c o := ⟨.kernel h,.kernel h⟩

abbrev StartLog (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) :=
  Recorded e sig (StartDetail w e sig)

theorem StartLog.pause (p : SlotModel.KernelInterruption w e sig k b c o) (ctl : RunControl b) :
    StartLog w e sig k b c o :=
  ⟨.kernel (.inl p),.pause p ctl⟩

theorem StartLog.ret (r : SlotModel.Retirement w e sig k b c o Form.ret) :
    StartLog w e sig k b c o :=
  ⟨.kernel (.inr ⟨_,r⟩),.ret r⟩

theorem start
    (plan : Resume.PlanCost e sig (ParkInstallTick e sig (SlotModel.KernelChecked w e sig)) n k b R) :
    Resume.PlanCost e sig (ParkInstallTick e sig (StartDetail w e sig)) n k b R :=
  ParkInstallTick.lift plan StartDetail.kernel

section
open Lean Elab Command

private def replay (roots : List Name) : CoreM Unit := do
  let dst := `Kernel.Proofs.Direct.ProcessSwitch.AfterFx
  let cold := `Kernel.Proofs.Direct.RunGuardCold
  let schedule := `Kernel.Proofs.Direct.Schedule
  let rename := fun (n : Name) =>
    if n == ``ParkInstallTick.start then ``start
    else if schedule.isPrefixOf n then n.replacePrefix schedule dst
    else if cold.isPrefixOf n then n.replacePrefix cold dst
    else n
  for name in roots do
    let env ← getEnv
    let some (.thmInfo th) := env.find? name | throwError "Missing installation theorem {name}"
    let rewrite := fun (e : Expr) => e.replace fun
      | .const n us =>
        let r := rename n
        if r != n && env.contains r then some (.const r us) else none
      | _ => none
    let type := rewrite th.type
    if type == th.type then throwError "Expected a startup instruction in {name}"
    addDecl (.thmDecl { name := rename name, type, value := rewrite th.value, levelParams := th.levelParams })

run_cmd liftCoreM (replay [
  ``parkSetRoot, ``parkSetNull, ``parkSetBase, ``parkWriteCurrent,
  ``ParkSteps.Schedule.start_switch_detail_logged,
  ``ParkSteps.Schedule.start_nulls_logged,
  ``ParkSteps.Schedule.start_zero_logged,
  ``ParkSteps.Schedule.start_args_logged,
  ``ParkSteps.Schedule.start_fs_args_logged,
  ``ParkSteps.Schedule.start_gs_args_logged,
  ``ParkSteps.Schedule.start_selectors_logged,
  ``ParkSteps.Schedule.start_bases_logged,
  ``ParkSteps.Schedule.segment_ret_logged,
  ``ParkSteps.Schedule.start_segments_logged,
  ``ParkSteps.SlotModel.Schedule.start_segment_call_logged,
  ``ParkSteps.SlotModel.Schedule.start_root_call_detail_logged,
  ``ParkSteps.SlotModel.Schedule.start_publish_logged,
  ``ParkSteps.SlotModel.Schedule.finish_load_logged])

end

end Kernel.Proofs.Direct.ProcessSwitch.AfterFx
