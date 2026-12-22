import Kernel.Proofs.ProcessSwitchVm
import Kernel.Proofs.ProcessFileRegularAnswer
import Kernel.Proofs.PrepMapSeekEntry
import Kernel.Proofs.AssemblySliceRefusedQuiet
import Kernel.Proofs.KeyHandoffFirst
import Kernel.Proofs.FamilyVmMmapReject

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits PhysicalPlan VisitInvariant)
open SlotModel.UserAlloc.Vm
open SlotModel.SysSeek (ReadByte onReads)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 620000

private theorem vmKeep (i : Fin 16) {p : Addr} (h : ReadByte p) : KB i p ∧ KU i p := by
  have inp := h.input
  rcases h with tab | area
  · exact ⟨tableB tab,tableKept tab⟩
  have sl := i.isLt
  exact ⟨lowB inp (by omega) (by unfold Window; omega) (by unfold Window; omega)
    (by unfold Window; omega),keptAt inp (by omega) (by unfold Window; omega)
      (by unfold Window; omega) (by unfold Window; omega)⟩

variable [Kernel.Proofs.NetworkConfig]

variable {P : Ram → Prop}
  (frame : ∀ {m n}, Frame ReadByte m n → P m → P n) (answer : AfterAnswer P)

include frame answer in
private theorem vmResult {K : Fin 16 → Addr → Prop} {w e sig b j i l}
    (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (cov : CoveredPrefix e sig b l) (next : NextUser (traceWith e sig b) j l)
    (old : P (traceWith e sig b j).cpu.external)
    (ctx : ∀ {p}, ReadByte p → K i p)
    (run : PhysicalPlan VisitInvariant w e sig b (MemEnd K w e sig b j i)
      (j+1) (traceWith e sig b (j+1))) :
    P (traceWith e sig b l).cpu.external := by
  obtain ⟨_,_,plan⟩ := run
  obtain ⟨t,d,lo,hi,_,_,⟨_,ans⟩,_,_,_,_,keep,_⟩ :=
    ProcessSwitch.byUser plan (fun s => s.priv) rfl entry.here.covered next.order next.user
  exact answer entry ans cov next (by omega) hi (frame (keep ReadByte fun _ hp => ctx hp) old)

include frame answer in
theorem vmRow : CallRow P (fun r => r = 18 ∨ r = 19 ∨ r = 20) := by
  intro w e sig b j i n ip l entry call num cov next old
  have ent := ProcessSwitch.handlerEntry entry
  have brk := vmResult (K := KB) frame answer entry cov next old (fun hp => (vmKeep i hp).1)
  have unmap := vmResult (K := KU) frame answer entry cov next old (fun hp => (vmKeep i hp).2)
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
        (frame (post.2.2.1.frame.mono fun _ hp => onReads i hp) old)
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

end Kernel.Proofs.Direct.ProcessFiles.Regular
