import Kernel.Proofs.ProcessOutsideRejectJournal
import Kernel.Proofs.ProcessOutExecRelease
import Kernel.Proofs.ProcessOutExecOrphan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Reject
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open RunGuardCold
open Assembly.Slice (CheckedTick)
open SlotModel.ProcessRun (releaseCost)
open SlotModel.FaultDispatch (cleanupCost CleanupStep Resources ExitStack)
open SlotModel.SysTransition (BadStart)
open UserMap (cr3Addr)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b f g z : PlatformState} {k l t : Nat} {i : Fin 16} {ret : Addr}

abbrev SweepTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) := WithUpdate (ReclaimTick w e sig b i)

theorem sweep (release : ProcRelease) (cleanup : Exec.Cleanup)
    (hb : Booted pin w e b) (exit : BadStart i (view f) (view g))
    (sel : SlotModel.Trap.Selected w e i g) (res : Resources i g.cpu.external)
    (tables : FsRun.RuntimeTables w g.cpu.external)
    (field : memLoad g.cpu.external (cr3Addr i) 64 = c6iMetalLayout.slotPml4 i) :
    Resume.PlanCost e sig (SweepTick w e sig b i)
      (releaseCost (view g) i 0x123ff00 + cleanupCost g.cpu.external i i) l g
      (TrapSweep w e sig i l g) := by
  have stack : ExitStack 0x123ff00 := ⟨by decide,by decide⟩
  have plan := release (k := l) (sig := sig) (ad := 0x123ff00) (ret := 0x200dc1)
    hb.2.1 sel exit.pc exit.sp exit.proc stack exit.ret res exit.current tables
  refine (plan.history.map (Q := SweepTick w e sig b i)
    fun _ _ _ _ _ hit => ⟨.release (g := g) hit.1.toTrapTick.avoid,hit.2⟩).bind
      (m := cleanupCost g.cpu.external i i) ?_
  rintro j c ⟨_,lo,visit,kept,span,used⟩
  apply ((Exec.orphanTrace cleanup visit hb.2.1 stack sel.image (visit.entry.cr3.trans field)).map
    (Q := SweepTick w e sig b i) fun _ _ _ _ edge hit =>
      ⟨.unmap (hit.1.clean edge),inodeUpdate hit.2⟩).weaken
  rintro t z ⟨path,ticks,len,out⟩
  exact ⟨⟨j,c,visit,lo,kept,span,used,ticks,len⟩,path,out⟩

theorem ordinarySweep (hb : Booted pin w e b) (ex : RejectedExit w e sig b i ret k f l g)
    (h : TrapSweep w e sig i l g t z) (before : Span e sig (CheckedTick w e sig b) k f t z) :
    ∃ j c, AnswerSweep w e sig i l g j c ∧ SweepScan w e sig b i ret k f g j c t z := by
  obtain ⟨j,c,visit,mid,kept,span,used,ticks,time⟩ := h.history
  obtain ⟨cov,state,_⟩ := h.path.traced ex.actual ex.covered
  have field := visit.entry.cr3.trans ex.root
  have lo := ex.elapsed
  refine ⟨j,c,AnswerSweep.ofFrames visit kept span ?_,?_⟩
  · exact fun hit => SlotModel.FaultDispatch.AvoidTrap.Step.release used hit
  exact ⟨⟨⟨l,g,j,c,ex,visit,field,h.path,time,h.out,rfl⟩,
    before,by omega,rejectedOuter ex h.out,CleanupStep.registration h.path ex.registered hb,
    cov,state⟩,ticks,time,h.out⟩

end Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Reject
