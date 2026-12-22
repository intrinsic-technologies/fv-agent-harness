import Kernel.Proofs.ProcessFileBytesExecReturn
import Kernel.Proofs.ProcessOutExecReleaseAlong
import Kernel.Proofs.ProcessOutExecOrphan
import Kernel.Proofs.FamilyExecSlotCleanup

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes.Image
open SlotModel.FaultDispatch (CleanupStep)
open SlotModel.FaultDispatch.PrepCleanup (CleanTick)
open ProcessOutside.Exec (ReleaseAlong Cleanup WithInodes cleanupPool)
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.ProcessRun.Family
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {b a d c f z : PlatformState} {k j n l m t u : Nat} {ip : Addr}

theorem failed (history : UserScans) (schedule : ScanBound)
    (release : ReleaseAlong) (cleanup : Cleanup)
    (ent : PhysicalEntry LiveQueueVisits w e sig b k i)
    (cut : CommitInput w e sig b k i ip j a) (words : ExecReplyWords i a.cpu.external)
    (v : ExecFailed w e sig b i j a l f) (cov : CoveredPrefix e sig b m)
    (part : Adjacent (traceWith e sig b) k m) (kl : k < l) (le : l ≤ m)
    (front : Protected (traceWith e sig b) (k+1) l) :
    Backward (traceWith e sig b) (k+1) m := by
  have hb := ent.here.boot
  have plan := release (k := l) (sig := sig) (ad := 0x123fe70) (ret := 0x201c48)
    hb.2.1 (SlotModel.Trap.Selected.ofSlot v.selected)
    v.start.pc v.start.sp v.start.arg execExitStack v.start.ret
    (v.faultResourcesFrom cut) (v.currentFrom cut)
  obtain ⟨u,c,path,hi,visit,keep,retains,span,sub⟩ :=
    KeyHandoff.before_user plan.toPrefix v.state v.covered
      (fun hit => hit.control.1.1.1.1.priv.1) le part.later
  have lo := path.fold (fun q _ => l ≤ q) (Nat.le_refl _)
    (fun _ _ _ _ h _ _ => Nat.le.step h)
  obtain ⟨_,atC,_⟩ := path.traced v.state v.covered
  have along : Along (traceWith e sig b) l u := keep v.state v.covered
  have h := visit.entry
  have raw := cleanup (k := u) (sig := sig) hb.2.1 h.selected h.pc h.sp execExitStack
    h.regs.proc h.regs.idx h.paging visit.current (fun _ => h.cr3.trans (v.rootFrom cut))
  have clean := (Resume.PlanCost.recount raw h.cost).map
    (Q := WithInodes (CleanTick w e sig b)) fun _ _ _ _ edge hit => ⟨hit.1.clean edge,hit.2⟩
  obtain ⟨t,z,body,bound,_,time,out⟩ :=
    KeyHandoff.before_user clean.history.toPrefix atC (cov.mono hi)
      (fun hit => (RunGuardCold.cleanGuarded hb.1 hit.1).priv) hi part.later
  have reset := body.map (Q := CleanupStep w e sig) fun _ _ _ _ _ step => step.1.1.1
  have orphan : ExecOrphan w e sig i l f t z :=
    ⟨visit.steps.trans reset,h.active execExitStack v.selected.image visit.steps reset out,
      u,c,visit,retains,span,sub,body.map (fun _ _ _ _ _ step => CleanTick.tick step.1),time⟩
  have pre : Span e sig (ExecCleanupTick w e sig b f i) l f t z :=
    (span.map (Q := ExecCleanupTick w e sig b f i) fun _ _ _ _ _ step => .inl step).trans
      (body.map fun _ _ _ _ _ step => .inr step.1)
  obtain ⟨_,atZ,steps⟩ := body.traced atC (cov.mono hi)
  have cleared : Protected (traceWith e sig b) u t :=
    fun inode _ q low high => Region.ofInodes (steps q low high).2
      (cleanupPool hb.1 (steps q low high).1.1.1) inode
  exact afterOrphan history schedule ent cut words v orphan pre atZ cov part (by omega) bound
    ((front.trans along.protectedRows lo).trans cleared (by omega))

end Kernel.Proofs.Direct.ProcessFileBytes.Image
