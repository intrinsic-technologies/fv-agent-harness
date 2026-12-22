import Kernel.Proofs.FamilyExecCommitOwnerPlan
import Kernel.Proofs.ScheduleRunParkInstallReplay
import Kernel.Proofs.ScheduleRunParkBlocked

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

abbrev ExecSegmentTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) :=
  ParkInstallTick e sig (StartDetail w e sig)

theorem ExecSegmentTick.strong (h : ExecSegmentTick w e sig k c d o)
    (edge : Edge e sig k c d o) (b : PlatformState) : StrongTick w e sig b k c d o :=
  parkAnswerChecks edge h.1

structure ExecSegBack (w : InitialWorld) (e : PlatformEnv) (i : Fin 16)
    (d f : PlatformState) : Prop where
  ready : Ready w e f
  kernel : KernelState f
  kept : Kept d f
  debugctl : f.cpu.IA32_DEBUGCTL = d.cpu.IA32_DEBUGCTL
  pc : (view f).pc = 0x20185a
  regs : StackRegs i 0x123fe40 (view f)
  info : (view f).regs[15] = 0x123fea8
  frame : Frame Inputs d.cpu.external f.cpu.external
  ordinary : UserAccess.OrdinaryData f.cpu
  fs : Get_Segment_Base f.cpu.FS = .ok 0
  gs : Get_Segment_Base f.cpu.GS = .ok 0

theorem execSegmentRet (env : EnvValid c6iMetalLayout e) (p : Bases w e d c)
    (call : ExecSegCall i (view d)) :
    Resume.PlanCost e sig (ExecSegmentTick w e sig) 1 k c
      (fun _ f => ExecSegBack w e i d f) := by
  have pos := (p.keep 4 (by decide) (by decide)).trans call.sp
  have stack : Inside Inputs 0x123fe48 8 := by direct_bounds
  have read : memLoad c.cpu.external c.cpu.GPR[4] 64 = 0x20185a := by
    rw [pos]
    exact (p.frame.load (n := 64) stack).trans call.ret
  apply (parkInstallRet (P := StartDetail w e sig) (k := k) StartLog.pause StartLog.ret
    env p.ready p.kernel ip20751f p.pc (by decide) (by decide)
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

theorem execSegments (env : EnvValid c6iMetalLayout e) (sel : Selected w e i d)
    (call : ExecSegCall i (view d)) :
    Resume.PlanCost e sig (ExecSegmentTick w e sig) 15 k d
      (fun _ f => ExecSegBack w e i d f) := by
  have low : d.cpu.GPR[7].toNat < 2^47 := by
    have base : d.cpu.GPR[7] = 0 := call.base
    rw [base]; decide
  refine (Direct.RunGuardCold.ParkSteps.Schedule.start_selectors_logged (k := k) env sel.ready sel.kernel call.pc).bind
    (m := 10) ?_
  intro j a p
  exact (Direct.RunGuardCold.ParkSteps.Schedule.start_bases_logged (k := j) env p low).bind (m := 1) fun q =>
    execSegmentRet env q call

theorem ExecSegBack.selected (h : ExecSegBack w e i d f)
    (path : Span e sig (ExecSegmentTick w e sig) t d l f) (sel : Selected w e i d) :
    Selected w e i f := by
  have init : Registry.BootMemory d.cpu.external :=
    ⟨⟨sel.image,sel.memory.holes,sel.memory.slots⟩,
      sel.memory.installed,fun p hp => sel.memory.trap p (.inr hp)⟩
  have tables : Frame BootPT.area d.cpu.external f.cpu.external :=
    h.frame.mono fun _ hp => Inputs.tables hp
  have outside : Frame (NanoTime.outside w) d.cpu.external f.cpu.external :=
    path.fold (fun _ y => Frame (NanoTime.outside w) d.cpu.external y.cpu.external)
      (.refl _) fun _ _ _ _ prev _ step => prev.trans step.1.1.1.toStartCheck.outside
  have final := init.frame (Registry.switch_boot_bytes h.ready.world tables outside)
  exact ⟨h.ready,h.kernel,sel.system.transfer h.kept.regs,final.image,h.kept.root.trans sel.root,
    final.slot h.ready.toBoundary,by rw [h.debugctl]; exact sel.off⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
