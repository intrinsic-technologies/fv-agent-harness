import Kernel.Proofs.ProcessFileBlocksVm
import Kernel.Proofs.ProcessFileRegularCountMode

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits PhysicalPlan VisitInvariant)
open SlotModel.UserAlloc.Vm
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 620000

private theorem vmKeep (i : Fin 16) {p : Addr} (h : support p) : KB i p ∧ KU i p := by
  have range := inside h
  have inp : Inputs p := FsRun.Records.input ⟨by omega,by omega⟩
  have gaps : ¬ Window (0x20d410 + 912*i.val) 176 p ∧
      ¬ Window (0x20d210 + 912*i.val + 0x2f0) 16 p := by
    unfold Window
    rcases h with (inode | ⟨k,row⟩ | ⟨v,cwd⟩) | ⟨v,state⟩
    · omega
    · unfold Window at row; omega
    · unfold Window at cwd
      rcases Nat.lt_trichotomy v.val i.val with hv | hv | hv <;> omega
    · unfold Window at state
      rcases Nat.lt_trichotomy v.val i.val with hv | hv | hv <;> omega
  have usr : ¬ Window 0x62a980 8 p := by unfold Window; omega
  exact ⟨lowB inp (by omega) gaps.1 gaps.2 usr,keptAt inp (by omega) gaps.1 gaps.2 usr⟩

variable [Kernel.Proofs.NetworkConfig]

variable (answer : AfterAnswer both)

include answer in
private theorem vmResult {K : Fin 16 → Addr → Prop} {w e sig b j i l}
    (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (cov : CoveredPrefix e sig b l) (next : NextUser (traceWith e sig b) j l)
    (old : both (traceWith e sig b j).cpu.external)
    (ctx : ∀ {p}, support p → K i p)
    (run : PhysicalPlan VisitInvariant w e sig b (MemEnd K w e sig b j i)
      (j+1) (traceWith e sig b (j+1))) :
    both (traceWith e sig b l).cpu.external := by
  obtain ⟨_,_,plan⟩ := run
  obtain ⟨t,d,lo,hi,_,_,⟨_,ans⟩,_,_,_,_,keep,_⟩ :=
    ProcessSwitch.byUser plan (fun s => s.priv) rfl entry.here.covered next.order next.user
  exact answer entry ans cov next (by omega) hi (stableBoth (keep support fun _ hp => ctx hp) old)

include answer in
theorem vmBoth : CallRow both (fun r => r = 18 ∨ r = 19 ∨ r = 20) := by
  intro w e sig b j i n ip l entry call num cov next old
  have ent := ProcessSwitch.handlerEntry entry
  have brk := vmResult (K := KB) answer entry cov next old (fun hp => (vmKeep i hp).1)
  have unmap := vmResult (K := KU) answer entry cov next old (fun hp => (vmKeep i hp).2)
  rcases num with ok | ok | ok
  · exact brk (brkEnd ent call ok)
  · rcases mmapCover i (traceWith e sig b) j with h | h | h | h | h | h | h | h | h | h | h | h | h
    · have nr : regRax (traceWith e sig b j).cpu = 19 := BitVec.eq_of_toNat_eq ok
      have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
      obtain ⟨cost,sz,plan⟩ := SlotModel.SysTransition.History.quietAnswer call entry.here.boot
        entry.src chk fun src => SlotModel.SysTransition.History.answerPlan src call.env
          (mmapRejectedAnswer src.origin nr h)
      obtain ⟨t,d,_,hi,post⟩ := KeyHandoff.before_user plan.toPrefix rfl entry.here.covered
        (fun step => step.tick.kernel) next.order next.user
      have len := post.2.1
      have ready := RunGuardCold.refusedReady entry.here entry.src call
        (by unfold mmapRejectCost at sz; omega) post
      exact answer entry ready cov next (by omega) hi
        (replyBoth (i := i) post.2.2.1.frame old)
    · exact unmap (misalignedEnd ent call ⟨ok,h⟩)
    · exact unmap (outsideEnd ent call ⟨ok,h⟩)
    · exact unmap (tooLongEnd ent call ⟨ok,h⟩)
    · exact brk (smallEnd ent call ⟨ok,h⟩)
    · exact unmap (hugeMisalignedEnd ent call ⟨ok,h⟩)
    · exact unmap (hugeAboveEnd ent call ⟨ok,h⟩)
    · exact unmap (hugeTooLongEnd ent call ⟨ok,h⟩)
    · exact brk (hugeAllocEnd ent call ⟨ok,h⟩)
    · exact unmap (hugeShortEnd ent call ⟨ok,h⟩)
    · exact unmap (hugeEmptyEnd ent call ⟨ok,h⟩)
    · exact brk (freeAllocEnd ent call ⟨ok,h⟩)
    · exact brk (pageAllocEnd ent call ⟨ok,h⟩)
  exact unmap (munmapEnd ent call ok)

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
