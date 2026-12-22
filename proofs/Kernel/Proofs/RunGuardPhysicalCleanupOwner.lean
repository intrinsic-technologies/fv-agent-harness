import Kernel.Proofs.RunGuardPhysicalUnmapJournal

namespace Kernel.Proofs.Registry.PC.UnmapJournal
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Direct
open Direct.LoaderBoundary (AvoidCert Avoids)
open Direct.SlotModel.FaultDispatch
open Direct.SlotModel.ProcessRun (ownsFp)
open Direct.ProcessRun (entryAddr)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

theorem ownerWord (v : BitVec 32) :
    Avoids kept (Write.store 0x20d1f8 v).journal := by
  apply store (Journal.lowWord (a := 0x20d1f8) (by decide) (by decide) v) (by decide)
  · intro p hp hit
    unfold Window at hp
    simp only [BitVec.reduceToNat] at hp
    rcases hit with (u | ⟨j,h⟩) | pid | (c | d) | budget | admin
    · unfold Window at u
      omega
    · unfold Window at h
      omega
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
  · intro p hp hit
    unfold SlotModel.Trap.Ist at hit
    unfold Window at hp
    simp only [BitVec.reduceToNat] at hp
    omega

leaf_journal_in Kernel.Proofs.Registry.PC.UnmapJournal SlotModel.FaultDispatch.compareOwner
leaf_journal_in Kernel.Proofs.Registry.PC.UnmapJournal SlotModel.FaultDispatch.exit_current

theorem Checked.SlotModel.FaultDispatch.exit_fpu {x : View} {i : Fin 16} (pc : x.pc = 0x200fc5)
    (idx : x.regs[15].setWidth 32 = (bump i.val).setWidth 32) :
    UnmapJournal.Cert (ownerCost x.ram i) x (OwnerDropped x i) := by
  have cmp := Checked.SlotModel.FaultDispatch.compareOwner pc idx
  by_cases hit : ownsFp x.ram i = true
  · rw [ownerCost,ite_eq_left hit]
    refine AvoidCert.bind (k := 1) cmp ?_
    intro z h
    apply AvoidCert.atPc (h.pc.trans (ite_eq_left hit))
    refine AvoidCert.issue (Avoid.markOther _ _ ip200fce rfl Mx.unchanged rfl) rfl SlotModel.fpuOwner
      (fun _ => ownerWord _) fun _ => .done ⟨rfl,h.regs,?_⟩
    change memStore z.ram 0x20d1f8 0xffffffff#32 = _
    rw [h.ram,dropOwner,ite_eq_left hit]
  · rw [ownerCost,ite_eq_right hit]
    exact AvoidCert.weaken cmp fun _ h => ⟨h.pc.trans (ite_eq_right hit),h.regs,
      h.ram.trans (show x.ram = dropOwner x.ram i by rw [dropOwner,ite_eq_right hit])⟩

leaf_journal_in Kernel.Proofs.Registry.PC.UnmapJournal SlotModel.FaultDispatch.exit_test

end Kernel.Proofs.Registry.PC.UnmapJournal
