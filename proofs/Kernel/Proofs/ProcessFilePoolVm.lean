import Kernel.Proofs.ProcessFilePoolPlan
import Kernel.Proofs.ProcessFilePoolVmEffects
import Kernel.Proofs.ProcessOutsideVm

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

copy_replay Kernel.Proofs.FilePoolVm [
  Kernel.Proofs.Direct.ProcessOutside.VmProof.Tick =>
    Kernel.Proofs.Direct.ProcessFilePool.Vm.Tick,
  Kernel.Proofs.Direct.ProcessOutside.VmProof.Effects =>
    Kernel.Proofs.Direct.ProcessFilePool.Vm.Effects,
  Kernel.Proofs.Direct.ProcessOutside.VmProof.atCut =>
    Kernel.Proofs.Direct.ProcessFilePool.Vm.atCut,
  Kernel.Proofs.Direct.ProcessOutside.VmProof.framePlan =>
    Kernel.Proofs.Direct.ProcessFilePool.Vm.framePlan,
  Kernel.Proofs.Direct.ProcessOutside.VmProof.dispatch =>
    Kernel.Proofs.Direct.ProcessFilePool.Vm.dispatch,
  Kernel.Proofs.OutsideVM.Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.PBrkTick.visitEffects =>
    Kernel.Proofs.Direct.ProcessFilePool.Vm.brkEffects,
  Kernel.Proofs.OutsideVM.Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.PGrowTick.visitEffects =>
    Kernel.Proofs.Direct.ProcessFilePool.Vm.growEffects,
  Kernel.Proofs.OutsideVM.Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.PMmapTick.visitEffects =>
    Kernel.Proofs.Direct.ProcessFilePool.Vm.mmapEffects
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

namespace Kernel.Proofs.Direct.ProcessFilePool
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits VisitInvariant)
open SlotModel.UserAlloc.Vm (KB KU MemEnd mmapCover mmapRejectCost einval)
open Kernel.Proofs.FilePoolVm.Kernel.Proofs.OutsideVM.Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
set_option maxHeartbeats 1200000

private theorem vmCut {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j t : Nat} {i : Fin 16} {K : Fin 16 → Addr → Prop}
    (schedule : AnswerSchedule) (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (cov : CoveredPrefix e sig b t) (part : Interval (traceWith e sig b) j t)
    (path : ∃ n, 0 < n ∧ Resume.PlanCost e sig (Vm.Tick VisitInvariant w e sig b)
      n (j+1) (traceWith e sig b (j+1)) (MemEnd K w e sig b j i)) :
    Keeps (traceWith e sig b) (j+1) t := by
  intro fd ob inode held
  obtain ⟨_,_,plan⟩ := path
  obtain ⟨l,c,lo,hi,span,atC,stop,_⟩ :=
    ProcessSwitch.byUser plan (fun hit => hit.1.priv) rfl entry.here.covered part.order part.user
  obtain ⟨_,_,ticks⟩ := span.traced rfl entry.here.covered
  have before : Keeps (traceWith e sig b) (j+1) l :=
    keepsOfFrames fun k low high => (ticks k low high).2
  have after : Keeps (traceWith e sig b) l t :=
    schedule entry stop atC cov (by omega) hi
      (fun k low high => part.quiet k (by omega) high) part.user
      (fun k low high => part.live k (by omega) high)
  exact before.trans after (by omega) held

theorem vmRow (schedule : AnswerSchedule) : Row (fun r => 18 ≤ r ∧ r ≤ 20) := by
  unfold Row
  dsimp only
  intro w e sig b j i n ip t entry call range cov part _ fd ob inode held
  change 18 ≤ (regRax (traceWith e sig b j).cpu).toNat ∧
    (regRax (traceWith e sig b j).cpu).toNat ≤ 20 at range
  have ent := ProcessSwitch.handlerEntry entry
  have brk := vmCut (K := KB) schedule entry cov part
  have unmap := vmCut (K := KU) schedule entry cov part
  have three : (regRax (traceWith e sig b j).cpu).toNat = 18 ∨
      (regRax (traceWith e sig b j).cpu).toNat = 19 ∨
      (regRax (traceWith e sig b j).cpu).toNat = 20 := by omega
  rcases three with ok | ok | ok
  · exact brk (brkEnd ent call ok) held
  · rcases mmapCover i (traceWith e sig b) j with h | h | h | h | h | h | h | h | h | h | h | h | h
    · have nr : regRax (traceWith e sig b j).cpu = 19 := BitVec.eq_of_toNat_eq (by rw [ok]; rfl)
      exact fromPlan schedule entry cov part (ProcessOutside.answerPlan (r := einval) (cost := mmapRejectCost (traceWith e sig b) j)
        entry call (by unfold mmapRejectCost; omega) (fun src => ProcessOutside.VmProof.mmapRejectedAnswer src nr h)) held
    · exact unmap (misalignedEnd ent call ⟨ok,h⟩) held
    · exact unmap (outsideEnd ent call ⟨ok,h⟩) held
    · exact unmap (tooLongEnd ent call ⟨ok,h⟩) held
    · exact brk (smallEnd ent call ⟨ok,h⟩) held
    · exact unmap (hugeMisalignedEnd ent call ⟨ok,h⟩) held
    · exact unmap (hugeAboveEnd ent call ⟨ok,h⟩) held
    · exact unmap (hugeTooLongEnd ent call ⟨ok,h⟩) held
    · exact brk (hugeAllocEnd ent call ⟨ok,h⟩) held
    · exact unmap (hugeShortEnd ent call ⟨ok,h⟩) held
    · exact unmap (hugeEmptyEnd ent call ⟨ok,h⟩) held
    · exact brk (freeAllocEnd ent call ⟨ok,h⟩) held
    · exact brk (pageAllocEnd ent call ⟨ok,h⟩) held
  · exact unmap (munmapEnd ent call ok) held

end Kernel.Proofs.Direct.ProcessFilePool
