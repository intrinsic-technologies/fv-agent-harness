import Kernel.Proofs.ScheduleRunParkSwitchTrace
import Kernel.Proofs.UserFaultSurvivorRoot

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.Schedule (LoadSite LoadTarget InstallBytes Locals
  RootCall root_call_view owner_root_call_logged carry_prior)
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum)
open Kernel.Proofs.Direct.ProcessRun (fieldAddr)
open Kernel.Proofs.Direct.UserRun (TableFrame UserMemory)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {base b c x : PlatformState} {k j : Nat} {v : Fin 16} {fs ret : Addr}
  {a d : PlatformState} {o : StepObs}

theorem SurvivorCall.switchPhys (h : SurvivorCall w e v b c) (he : EnvValid c6iMetalLayout e)
    (hw : valid w) (installed : Direct.Schedule.Installed b.cpu.external (some v)) :
    Resume.PlanCost e sig (RunGuardCold.ParkSwitchTick w e sig (some v)) 2 k c
      (fun _ d => SurvivorRooted w e v b d ∧ d.cpu.MXCSR = c.cpu.MXCSR ∧
        Frame (Resume.StableByte w) c.cpu.external d.cpu.external) := by
  have stack : Inside Inputs c.cpu.GPR[4] 8 := by rw [h.sp]; direct_bounds
  have word : memLoad c.cpu.external c.cpu.GPR[4] 64 = 0x201fad := by rw [h.sp]; exact h.word
  apply (RunGuardCold.parkSwitchTrace (k := k) (i := some v) (Trap.handler he) h.ctx.ready h.ctx.back
    h.ctx.segments h.pc h.src (installed.kept h.kept) stack word (by decide)).weaken
  intro _ d sw
  have tables : Frame BootPT.area c.cpu.external d.cpu.external :=
    sw.stable.mono fun _ hp => Inputs.stable hw (Direct.Inputs.tables hp)
  have ctxD := h.ctx.switched sw.ready sw.back sw.data (sw.caches.cs h.ctx.cs)
    (sw.caches.stack h.ctx.ss) tables (sw.system h.ctx.system)
  have ownIn : Inside Inputs 0x20d1f8 4 := SlotModel.fpuOwner.mono fun _ hp => hp.input
  refine ⟨⟨ctxD,sw.pc,by rw [sw.sp,h.sp]; decide,h.saved.afterRet sw.keep,sw.selected,?_,?_⟩,
    sw.mxcsr,sw.stable⟩
  · unfold Schedule.owner
    rw [(sw.stable.mono fun _ hp => Inputs.stable hw hp).load (n := 32) ownIn]
    exact h.owned
  · exact h.frame.trans (sw.stable.mono fun _ hp => Inputs.stable hw hp.input)

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
