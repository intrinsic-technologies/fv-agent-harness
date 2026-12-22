import Kernel.Proofs.RegistryPCJournalRule
import Kernel.Proofs.RegistryPCJournalRestore
import Kernel.Proofs.UserFaultUnmapCalls
import Kernel.Proofs.UserFaultUnmapBranch
import Kernel.Proofs.UserFaultUnmapSelect

namespace Kernel.Proofs.Registry.PC.Journal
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

theorem lowWord {a : Addr} (lo : 0x20d1f0 ≤ a.toNat) (hi : a.toNat + 4 ≤ 0x20d200)
    (v : BitVec 32) : Avoids kept (Write.store a v).journal := by
  refine .store (.store ?_ ?_) ?_ (by omega)
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · rintro p hp (⟨j,h⟩ | ⟨j,h⟩ | h)
    · unfold Window at hp h
      omega
    · unfold Window at hp h
      omega
    · unfold Window at hp
      omega

theorem exitWord {a : Addr} (ha : ExitStack a) (v : Addr) :
    Avoids kept (Write.store (a-8) v).journal := by
  have lo := ha.lo
  have hi := ha.hi
  have w := ha.word
  exact above (by omega) (by omega)

registry_journal SlotModel.FaultDispatch.compareOwner
registry_journal SlotModel.FaultDispatch.exit_current

theorem Checked.SlotModel.FaultDispatch.exit_fpu {x : View} {i : Fin 16} (pc : x.pc = 0x200fc5)
    (idx : x.regs[15].setWidth 32 = (bump i.val).setWidth 32) :
    Journal.Cert (ownerCost x.ram i) x (OwnerDropped x i) := by
  have cmp := Checked.SlotModel.FaultDispatch.compareOwner pc idx
  by_cases hit : ownsFp x.ram i = true
  · rw [ownerCost,ite_eq_left hit]
    refine AvoidCert.bind (k := 1) cmp ?_
    intro z h
    apply AvoidCert.atPc (h.pc.trans (ite_eq_left hit))
    refine AvoidCert.issue (Mx.mark _ _ ip200fce rfl Mx.unchanged) rfl SlotModel.fpuOwner
      (fun _ => lowWord (a := 0x20d1f8) (by decide) (by decide) _) fun _ => .done ⟨rfl,h.regs,?_⟩
    change memStore z.ram 0x20d1f8 0xffffffff#32 = _
    rw [h.ram,dropOwner,ite_eq_left hit]
  · rw [ownerCost,ite_eq_right hit]
    exact AvoidCert.weaken cmp fun _ h => ⟨h.pc.trans (ite_eq_right hit),h.regs,
      h.ram.trans (show x.ram = dropOwner x.ram i by rw [dropOwner,ite_eq_right hit])⟩

theorem Checked.SlotModel.FaultDispatch.exit_clear {x : View} (pc : x.pc = 0x200fed) :
    Journal.Cert 1 x
      (fun y => y = ⟨0x200ff7,x.regs,x.flags,memStore x.ram 0x20d1f0 0xffffffff#32⟩) := by
  apply AvoidCert.atPc pc
  exact .issue (Mx.mark _ _ ip200fed rfl Mx.unchanged) rfl SlotModel.currentSlot
    (fun _ => lowWord (a := 0x20d1f0) (by decide) (by decide) _) fun _ => .done rfl

theorem Checked.SlotModel.FaultDispatch.exit_call {a : Addr} {i : Fin 16} {x : View} (pc : x.pc = 0x200fbd) (sp : x.regs[4] = a)
    (ha : ExitStack a) (bx : x.regs[3] = entryAddr i) :
    Journal.Cert 2 x (ExitCall x a 0x205620 0x200fc5 (entryAddr i)) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (Mx.mark _ _ ip200fbd rfl Mx.unchanged) with [bx]
  refine AvoidCert.call (Mx.mark _ _ ip200fc0 rfl Mx.unchanged) 0x205620 0x200fc5
    (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · simpa [sp] using ha.safe
  · simpa [sp] using exitWord ha 0x200fc5
  apply AvoidCert.done
  refine ⟨rfl,by simp [sp],by simp,?_,by simp [sp]⟩
  intro j hj keep
  simp at keep
  simp (disch := omega)

theorem Checked.SlotModel.FaultDispatch.exit_root {a : Addr} {x : View} (pc : x.pc = 0x200fe1) (sp : x.regs[4] = a)
    (ha : ExitStack a) (root : WordAt x.ram 0x20d010 0x1a00000) :
    Journal.Cert 2 x (ExitCall x a 0x2074ec 0x200fed c6iMetalLayout.kernelPml4) := by
  have load : memLoad x.ram 0x20d010 64 = 0x1a00000 := root.read
  apply AvoidCert.atPc pc
  slot_avoid_step (Mx.mark _ _ ip200fe1 rfl Mx.unchanged) with [load]
  · slot_guard []
  refine AvoidCert.call (Mx.mark _ _ ip200fe8 rfl Mx.unchanged) 0x2074ec 0x200fed
    (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · simpa [sp] using ha.safe
  · simpa [sp] using exitWord ha 0x200fed
  apply AvoidCert.done
  refine ⟨rfl,by simp [sp],?_,?_,by simp [sp]⟩
  · change _ = 0x1a00000#64
    simpa using load
  · intro j hj keep
    simp at keep
    simp (disch := omega)

registry_journal SlotModel.FaultDispatch.exit_test

end Kernel.Proofs.Registry.PC.Journal
