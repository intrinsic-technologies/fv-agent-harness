import Kernel.Proofs.FamilyExecSlotRestoreSeg
import Kernel.Proofs.UserCopyParkInstall

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.Schedule (StartDetail StartLog Bases ip20751f)
open Direct.RunGuardCold (ParkInstallTick parkInstallRet parkAnswerChecks)
open Direct.RoleLoader (StackRegs)
open Assembly.Slice (StrongTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b c d f : PlatformState} {k j l t : Nat} {o : StepObs} {m : Ram}

theorem execSegmentRetChecked (env : EnvValid c6iMetalLayout e) (p : Bases w e d c)
    (call : ExecSegCall i (view d)) :
    CopyGuard.NoPlan e sig (ExecSegmentTick w e sig) 1 k c
      (fun _ f => ExecSegBack w e i d f) := by
  have pos := (p.keep 4 (by decide) (by decide)).trans call.sp
  have stack : Inside Inputs 0x123fe48 8 := by direct_bounds
  have read : memLoad c.cpu.external c.cpu.GPR[4] 64 = 0x20185a := by
    rw [pos]
    exact (p.frame.load (n := 64) stack).trans call.ret
  apply (RunGuardCold.CopyInstall.parkInstallRet (P := StartDetail w e sig) (k := k) StartLog.pause StartLog.ret
    env p.ready p.kernel ip20751f p.pc (by decide) (by unfold CopyGuard.NoEntry; decide)
    (pos.symm ▸ stack) read (by decide)).weaken
  intro _ f back
  have keep : KeepsRegs [0,1,2,4] d.cpu.GPR f.cpu.GPR :=
    KeepsRegs.trans (p.keep.mono (by simp)) (back.keep.mono (by simp))
  refine ⟨back.ready,back.kernel,p.kept.trans back.kept,back.data.debugctl.trans p.debugctl,
    back.pc,⟨back.sp.trans (by rw [pos]; rfl),(keep 5 (by decide) (by decide)).trans call.bp,
      (keep 3 (by decide) (by decide)).trans call.bx⟩,(keep 15 (by decide) (by decide)).trans call.info,
    p.frame.trans (back.stable.mono fun _ hp => Inputs.stable p.ready.world hp),
    p.ordinary.transfer back.data.ds back.data.es back.data.fs back.data.gs,?_,?_⟩
  · have base : d.cpu.GPR[7] = 0 := call.base
    rw [back.data.fs,p.fs,base]
  · rw [back.data.gs]; exact p.gs

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
copy_scan_replay Kernel.Proofs.CopyScan [
  Kernel.Proofs.Direct.SlotModel.Schedule.carry_prior => Kernel.Proofs.Direct.CopyGuard.installPrior,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execSegmentRet =>
    Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execSegmentRetChecked
] in
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecRestoring.segmentPlanQ
