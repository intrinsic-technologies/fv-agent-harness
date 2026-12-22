import Kernel.Proofs.ProcessFileBytesPaths
import Kernel.Proofs.ProcessFileBytesSchedule
import Kernel.Proofs.ProcessOutsideAnswer
import Kernel.Proofs.ProcessSwitchVm
import Kernel.Proofs.ProcessFileBytesVmEffects
import Kernel.Proofs.ProcessOutsideVm

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

copy_replay Kernel.Proofs.FileBytesVm [
  Kernel.Proofs.Direct.ProcessOutside.VmProof.Tick =>
    Kernel.Proofs.Direct.ProcessFileBytes.Vm.Tick,
  Kernel.Proofs.Direct.ProcessOutside.VmProof.Effects =>
    Kernel.Proofs.Direct.ProcessFileBytes.Vm.Effects,
  Kernel.Proofs.Direct.ProcessOutside.VmProof.atCut =>
    Kernel.Proofs.Direct.ProcessFileBytes.Vm.atCut,
  Kernel.Proofs.Direct.ProcessOutside.VmProof.framePlan =>
    Kernel.Proofs.Direct.ProcessFileBytes.Vm.framePlan,
  Kernel.Proofs.Direct.ProcessOutside.VmProof.dispatch =>
    Kernel.Proofs.Direct.ProcessFileBytes.Vm.dispatch,
  Kernel.Proofs.OutsideVM.Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.PBrkTick.visitEffects =>
    Kernel.Proofs.Direct.ProcessFileBytes.Vm.brkEffects,
  Kernel.Proofs.OutsideVM.Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.PGrowTick.visitEffects =>
    Kernel.Proofs.Direct.ProcessFileBytes.Vm.growEffects,
  Kernel.Proofs.OutsideVM.Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.PMmapTick.visitEffects =>
    Kernel.Proofs.Direct.ProcessFileBytes.Vm.mmapEffects
] in
  Kernel.Proofs.OutsideVM.Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.brkEnd
  Kernel.Proofs.OutsideVM.Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.misalignedEnd
  Kernel.Proofs.OutsideVM.Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.outsideEnd
  Kernel.Proofs.OutsideVM.Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.tooLongEnd
  Kernel.Proofs.OutsideVM.Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.smallEnd
  Kernel.Proofs.OutsideVM.Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.hugeMisalignedEnd
  Kernel.Proofs.OutsideVM.Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.hugeAboveEnd
  Kernel.Proofs.OutsideVM.Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.hugeTooLongEnd
  Kernel.Proofs.OutsideVM.Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.hugeAllocEnd
  Kernel.Proofs.OutsideVM.Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.hugeShortEnd
  Kernel.Proofs.OutsideVM.Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.hugeEmptyEnd
  Kernel.Proofs.OutsideVM.Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.freeAllocEnd
  Kernel.Proofs.OutsideVM.Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.pageAllocEnd
  Kernel.Proofs.OutsideVM.Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.munmapEnd

namespace Kernel.Proofs.Direct.ProcessFileBytes
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits VisitInvariant)
open SlotModel.UserAlloc.Vm (KB KU MemEnd mmapCover mmapRejectCost einval)
open Kernel.Proofs.FileBytesVm.Kernel.Proofs.OutsideVM.Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
set_option maxHeartbeats 1200000

private theorem vmCut {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j t : Nat} {i : Fin 16} {K : Fin 16 → Addr → Prop}
    (resume : ResumeAnswer) (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (cov : CoveredPrefix e sig b t) (adj : Adjacent (traceWith e sig b) j t)
    (ctx : ∀ {v p}, v ≠ i → RoleLoader.ContextRegion v p → K i p)
    (path : ∃ n, 0 < n ∧ Resume.PlanCost e sig (Vm.Tick VisitInvariant w e sig b)
      n (j+1) (traceWith e sig b (j+1)) (MemEnd K w e sig b j i)) :
    Backward (traceWith e sig b) (j+1) t := by
  obtain ⟨_,_,plan⟩ := path
  obtain ⟨l,d,lo,hi,mid,span,answer,_,_,_,roles,frame,_⟩ :=
    Preserves.callback plan rfl entry.here.covered adj.order adj.later
      (fun h => ⟨h.1.priv,h.2.mono (fun _ hp => .inl hp),h.2.mono fun _ hp => .inr hp⟩)
  have actual := (span.traced rfl entry.here.covered).2.1
  have stop : Stopped w e sig b j i l d := by
    refine ⟨answer,?_⟩
    intro u ne p hp
    rcases hp.survivor with h | h
    · exact frame (RoleLoader.ContextRegion u) (fun _ hq => ctx ne hq) p h
    refine roles p ⟨u,?_⟩
    unfold SlotModel.ProcessRun.Orphan.identity Window at h
    unfold Window
    omega
  exact (mid (entryInvariant entry)).2.trans (resume entry stop actual cov (by omega) hi adj) hi

theorem vmRow (resume : ResumeAnswer) : NonWriteRow (fun r => 18 ≤ r ∧ r ≤ 20) := by
  intro w e sig b j i n ip t entry call range cov adj
  change 18 ≤ (regRax (traceWith e sig b j).cpu).toNat ∧
    (regRax (traceWith e sig b j).cpu).toNat ≤ 20 at range
  have ent := ProcessSwitch.handlerEntry entry
  have brk := vmCut (K := KB) resume entry cov adj (fun ne h => SlotModel.UserAlloc.Vm.contextB ne h)
  have unmap := vmCut (K := KU) resume entry cov adj (fun ne h => SlotModel.UserAlloc.Vm.contextKept ne h)
  have three : (regRax (traceWith e sig b j).cpu).toNat = 18 ∨
      (regRax (traceWith e sig b j).cpu).toNat = 19 ∨
      (regRax (traceWith e sig b j).cpu).toNat = 20 := by omega
  rcases three with ok | ok | ok
  · exact brk (brkEnd ent call ok)
  · rcases mmapCover i (traceWith e sig b) j with h | h | h | h | h | h | h | h | h | h | h | h | h
    · have nr : regRax (traceWith e sig b j).cpu = 19 := BitVec.eq_of_toNat_eq (by rw [ok]; rfl)
      exact filePlan resume entry cov adj (ProcessOutside.answerWithPeers (r := einval) (cost := mmapRejectCost (traceWith e sig b) j)
        entry call (by unfold mmapRejectCost; omega) (fun src => ProcessOutside.VmProof.mmapRejectedAnswer src nr h))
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
  · exact unmap (munmapEnd ent call ok)

end Kernel.Proofs.Direct.ProcessFileBytes
