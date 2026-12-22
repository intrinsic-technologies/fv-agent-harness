import Kernel.Proofs.RunGuardPhysicalLast
import Kernel.Proofs.ProcessOutsideRescanFrames
import Kernel.Proofs.ProcessOutsideRejectSweep
import Kernel.Proofs.ProcessOutExecAlong

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Reject
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open RunGuardCold
open Assembly.Slice (CheckedTick)
open SlotModel.FaultDispatch (CleanupStep Resources ExitStack)
open SlotModel.FaultDispatch.PrepCleanup (CleanTick)
open SlotModel.SysTransition (BadStart)
open UserMap (cr3Addr)
open ProcessSwitch (beforeUser)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b f g : PlatformState} {l t : Nat} {i : Fin 16}

theorem completedSweep (release : Exec.ReleaseAlong) (cleanup : Exec.CleanupMeta)
    (hb : Booted pin w e b) (exit : BadStart i (view f) (view g))
    (sel : SlotModel.Trap.Selected w e i g) (res : Resources i g.cpu.external)
    (field : memLoad g.cpu.external (cr3Addr i) 64 = c6iMetalLayout.slotPml4 i)
    (actual : traceWith e sig b l = g) (cov : CoveredPrefix e sig b l)
    (le : l ≤ t) (user : (traceWith e sig b t).cpu.CPL = 3) :
    let s := traceWith e sig b
    ∃ j m z, l ≤ j ∧ j ≤ m ∧ m < t ∧ s m = z ∧
      Span e sig (CheckedTick w e sig b) l g m z ∧ TrapSweep w e sig i l g m z ∧
      SlotModel.ReleaseVisit w e sig i i 0x123ff00 0x200dc1 l (s l) j (s j) ∧
      Release.Along s l j ∧ PositionSpan s j m := by
  have stack : ExitStack 0x123ff00 := ⟨by decide,by decide⟩
  have plan := release (k := l) (sig := sig) (ad := 0x123ff00) (ret := 0x200dc1)
    hb.2.1 sel exit.pc exit.sp exit.proc stack exit.ret res exit.current
  obtain ⟨j,c,lo,jt,head,atC,visit,along,kept,span,used⟩ :=
    beforeUser plan (fun hit => hit.control.1.1.1.1.priv.2) actual cov sel.ready.core.priv le user
  have covered := (head.traced actual cov).1
  have h := visit.entry
  have reset := cleanup (k := j) (sig := sig) hb.2.1 h.selected h.pc h.sp stack h.regs.proc
    h.regs.idx h.paging visit.current (fun _ => h.cr3.trans field)
  obtain ⟨m,z,len,mt,tail,atZ,out⟩ := beforeUser (reset.recount h.cost)
    (fun hit => cleanupKernelEnd hit.1.1) atC covered h.selected.ready.core.priv (Nat.le_of_lt jt) user
  have clean := tail.map (Q := CleanTick w e sig b) fun _ _ _ _ edge hit => hit.1.1.clean edge
  have body := clean.map (Q := CleanupStep w e sig) fun _ _ _ _ _ hit => hit.1.1
  have checked := head.map (Q := CheckedTick w e sig b) fun _ _ _ _ _ hit =>
    (ReclaimTick.release (g := g) (b := b) (i := i) hit.avoid).checked
  have frames := tail.map (Q := fun _ a d _ => Frame PositionBytes a.cpu.external d.cpu.external)
    fun _ _ _ _ edge hit => cleanPositions hb.1 edge hit
  refine ⟨j,m,z,by omega,by omega,mt,atZ,
    checked.trans (clean.map fun _ _ _ _ _ hit => hit.1.2),
    ⟨⟨j,c,visit,lo,kept,span,used,clean.map (fun _ _ _ _ _ hit => CleanTick.tick hit),len⟩,
      visit.steps.trans body,h.active stack sel.image visit.steps body out⟩,
    ?_,along actual cov,positionSpan frames atC covered (fun hit => hit)⟩
  rw [actual,atC]
  exact visit

end Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Reject
