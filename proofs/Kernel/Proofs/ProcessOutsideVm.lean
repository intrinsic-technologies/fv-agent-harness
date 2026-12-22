import Kernel.Proofs.ProcessOutsideVmEffects
import Kernel.Proofs.ProcessSwitchReplies
import Kernel.Proofs.ProcessOutsidePlan
import Kernel.Proofs.ProcessOutsideVisits

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

copy_replay Kernel.Proofs.OutsideVM [
  Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalTick => Kernel.Proofs.Direct.ProcessOutside.VmProof.Tick,
  Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.cut => Kernel.Proofs.Direct.ProcessOutside.VmProof.atCut,
  Kernel.Proofs.Direct.NetRun.DenialVisit.PassiveEffects => Kernel.Proofs.Direct.ProcessOutside.VmProof.Effects,
  Kernel.Proofs.Direct.NetRun.DenialVisit.passivePlan => Kernel.Proofs.Direct.ProcessOutside.VmProof.framePlan,
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitRead.entryPlan => Kernel.Proofs.Direct.ProcessOutside.VmProof.dispatch,
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.Protected => Kernel.Proofs.Direct.ProcessOutside.Save.Protected,
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.Safe.Proof => Kernel.Proofs.Direct.ProcessOutside.Save.Safe.Proof,
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Framed.brkRouted => Kernel.Proofs.Direct.ProcessOutside.VmProof.brkRouted,
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Framed.mmapRouted => Kernel.Proofs.Direct.ProcessOutside.VmProof.mmapRouted,
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Phys.Framed.munmapRouted => Kernel.Proofs.Direct.ProcessOutside.VmProof.munmapRouted,
  Kernel.Proofs.Direct.NetRun.DenialVisit.Widen => Kernel.Proofs.Direct.ProcessOutside.VmProof.Wide,
  Kernel.Proofs.Registry.PC.PhysicalJournal.above => Kernel.Proofs.Direct.ProcessOutside.VmProof.above,
  Kernel.Proofs.Registry.PC.PhysicalJournal.brkAvoid => Kernel.Proofs.Direct.ProcessOutside.VmProof.brkAvoid,
  Kernel.Proofs.Registry.PC.PhysicalJournal.countAvoidAny => Kernel.Proofs.Direct.ProcessOutside.VmProof.countAvoidAny,
  Kernel.Proofs.Registry.PC.PhysicalJournal.cellAvoid => Kernel.Proofs.Direct.ProcessOutside.VmProof.cellAvoid
] in
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.brkEnd
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.misalignedEnd
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.outsideEnd
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.tooLongEnd
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.smallEnd
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.hugeMisalignedEnd
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.hugeAboveEnd
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.hugeTooLongEnd
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.hugeAllocEnd
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.hugeShortEnd
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.hugeEmptyEnd
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.freeAllocEnd
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.pageAllocEnd
  Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.munmapEnd

namespace Kernel.Proofs.Direct.ProcessOutside
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits VisitInvariant)
open SlotModel.UserAlloc.Vm (KB KU MemEnd mmapCover mmapRejectCost einval)
open Kernel.Proofs.OutsideVM.Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm

private theorem vmCut {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j t : Nat} {i : Fin 16} {K : Fin 16 → Addr → Prop}
    (entry : PhysicalEntry LiveQueueVisits w e sig b j i) (lt : j < t)
    (path : ∃ n, 0 < n ∧ Resume.PlanCost e sig (VmProof.Tick VisitInvariant w e sig b)
      n (j+1) (traceWith e sig b (j+1)) (MemEnd K w e sig b j i)) :
    Cut w e sig b j i t := by
  obtain ⟨_,_,plan⟩ := path
  exact fromPlan entry lt plan.toPrefix
    (Preserves.of_step fun _ h => metadata h.2) (fun _ stop => .answer stop.1)

theorem vmRow : Row (fun r => 18 ≤ r ∧ r ≤ 20) := by
  intro w e sig b j i n ip t entry call range _ lt
  have ent := ProcessSwitch.handlerEntry entry
  have brk := vmCut (K := KB) entry lt
  have unmap := vmCut (K := KU) entry lt
  have three : (regRax (traceWith e sig b j).cpu).toNat = 18 ∨
      (regRax (traceWith e sig b j).cpu).toNat = 19 ∨
      (regRax (traceWith e sig b j).cpu).toNat = 20 := by omega
  rcases three with ok | ok | ok
  · exact brk (brkEnd ent call ok)
  · rcases mmapCover i (traceWith e sig b) j with h | h | h | h | h | h | h | h | h | h | h | h | h
    · have nr : regRax (traceWith e sig b j).cpu = 19 := BitVec.eq_of_toNat_eq (by rw [ok]; rfl)
      exact ofFilePlan entry lt (answerPlan (r := einval) (cost := mmapRejectCost (traceWith e sig b) j)
        entry call (by unfold mmapRejectCost; omega) (fun src => VmProof.mmapRejectedAnswer src nr h))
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

end Kernel.Proofs.Direct.ProcessOutside
