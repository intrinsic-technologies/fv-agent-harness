import Kernel.Proofs.FamilyVmBrkJournal
import Kernel.Proofs.FamilyVmGrowJournal
import Kernel.Proofs.FamilyVmGrowTail
import Kernel.Proofs.PrepCleanupReload
import Kernel.Proofs.AssemblyLeafRule

namespace Kernel.Proofs.Registry.PC.PhysicalJournal
open Direct Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Direct.LoaderBoundary (Avoids)
open Direct.ProcessRun (fieldAddr field_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem brkAvoid (s : Fin 16) (v : Addr) :
    Avoids (Widen Journal.kept) (Write.store (fieldAddr s 0x2f0) v).journal := by
  have := field_nat s (off := 0x2f0) (by decide)
  apply widenStore (Journal.brkAvoid s v) (by omega)
  intro p hp hit
  unfold Window at hp
  rcases hit with (u | ⟨j,h⟩) | pid | (c | d) | budget | admin
  · unfold Window at u
    omega
  · unfold Window at h
    by_cases eq : s.val = j.val <;> omega
  · unfold Window at pid
    omega
  · unfold Window at c
    omega
  · unfold Window at d
    omega
  · unfold NetRun.BudgetBytes Window at budget
    omega
  · unfold Window at admin
    omega

leaf_journal SlotModel.UserAlloc.Brk.upper
leaf_journal SlotModel.UserAlloc.Brk.callShrink
leaf_journal SlotModel.UserAlloc.Brk.commit
leaf_journal SlotModel.UserAlloc.Brk.check
leaf_journal SlotModel.UserAlloc.Brk.refused
leaf_journal SlotModel.UserAlloc.Brk.round
leaf_journal SlotModel.UserAlloc.Brk.compareTop
leaf_journal SlotModel.UserAlloc.Brk.afterShrink
leaf_journal SlotModel.UserAlloc.Brk.success

leaf_journal Vm.growEnter
leaf_journal Vm.growFirst
leaf_journal Vm.growBack
leaf_journal Vm.growNext
leaf_journal Vm.growLeave
leaf_journal Vm.growCommit
leaf_journal Vm.growRestore
leaf_journal Schedule.ret_block

end Kernel.Proofs.Registry.PC.PhysicalJournal
