import Kernel.Proofs.FamilyVmPhysJournalBrk
import Kernel.Proofs.FamilyVmJournal
import Kernel.Proofs.FamilyVmMapLoggedHugeStores
import Kernel.Proofs.FamilyVmMmapHugeFixed

namespace Kernel.Proofs.Registry.PC.PhysicalJournal
open Direct Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Direct.LoaderBoundary (Avoids)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem countAvoidAny (s : Fin 16) (v : Addr) :
    Avoids (Widen Journal.kept) (Write.store (Direct.UserMap.countAddr s) v).journal := by
  have c := Direct.UserMap.count_nat s
  have hs := s.isLt
  apply widenStore (Journal.countAvoidAny s v) (by omega)
  intro p hp hit
  unfold Window at hp
  rw [c] at hp
  rcases hit with (u | ⟨j,h⟩) | pid | (cl | d) | budget | admin
  · unfold Window at u
    omega
  · unfold Window at h
    by_cases eq : s.val = j.val <;> omega
  · unfold Window at pid
    omega
  · unfold Window at cl
    omega
  · unfold Window at d
    omega
  · unfold NetRun.BudgetBytes Window at budget
    omega
  · unfold Window at admin
    omega

theorem cellAvoid (s : Fin 16) {p : Nat} (hp : p < 67) (j : Fin 512) {n : Nat} {v : BitVec n}
    (hn : n ≤ 64) : Avoids (Widen Journal.kept) (Write.store (SlotMap.cell s p j) v).journal := by
  have g := SlotMap.cell_geometry s hp j
  have b := (show ∀ i : Fin 16, 0x1a00000 ≤ (c6iMetalLayout.slotPml4 i).toNat from by decide) s
  have hn8 : n/8 ≤ 8 := by omega
  apply widenStore (Journal.cellAvoid s hp j hn) (by omega)
  intro q hq hit
  have := hit.bounds
  unfold Window at hq
  omega

leaf_journal SlotModel.UserAlloc.Unmap.enter
leaf_journal SlotModel.UserAlloc.Unmap.query
leaf_journal SlotModel.UserAlloc.Unmap.limit
leaf_journal SlotModel.UserAlloc.Unmap.select
leaf_journal SlotModel.UserAlloc.Unmap.choose
leaf_journal SlotModel.UserAlloc.Unmap.chooseHigh
leaf_journal SlotModel.UserAlloc.Unmap.small_call
leaf_journal SlotModel.UserAlloc.Unmap.huge_call
leaf_journal SlotModel.UserAlloc.Unmap.endSmall
leaf_journal SlotModel.UserAlloc.Unmap.endHuge
leaf_journal SlotModel.UserAlloc.Unmap.rejected
leaf_journal SlotModel.UserAlloc.munmap_dispatch
leaf_journal SlotModel.UserAlloc.munmap_align
leaf_journal SlotModel.UserAlloc.munmap4K
leaf_journal SlotModel.UserAlloc.munmap2M
leaf_journal SlotModel.UserAlloc.clear4K
leaf_journal SlotModel.UserAlloc.clear2M
leaf_journal SlotModel.UserAlloc.save4K
leaf_journal SlotModel.UserAlloc.save2M
leaf_journal SlotModel.UserAlloc.map2M
leaf_journal SlotModel.UserAlloc.huge_capacity
leaf_journal SlotModel.UserAlloc.user_huge_bytes
leaf_journal SlotModel.UserAlloc.user_unmap_range
leaf_journal SlotModel.UserAlloc.user_unmap_huge_range

end Kernel.Proofs.Registry.PC.PhysicalJournal
