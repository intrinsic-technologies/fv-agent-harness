import Kernel.Proofs.SlotUcPath

namespace Kernel.Proofs.Direct.SlotUc

open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
open Walk

structure Branch (m : Ram) (s : Fin 16) : Prop where
  root : WordAt m (SlotMap.cell s 0 0) (SlotMap.link s 1)
  nic : WordAt m (SlotMap.cell s 1 2) 0x1a06023
  uart : WordAt m (SlotMap.cell s 1 3) 0x1a07023

inductive Entry (s : Fin 16) : Addr → Prop where
  | root : Entry s (SlotMap.cell s 0 0)
  | nic : Entry s (SlotMap.cell s 1 2)
  | uart : Entry s (SlotMap.cell s 1 3)

def used (s : Fin 16) (p : Addr) : Prop :=
  ∃ a, Entry s a ∧ ∃ i < 8, p = a + BitVec.ofNat 64 i

variable {m n : Ram} {s : Fin 16} {v : Addr}

theorem Entry.byte {a : Addr} (h : Entry s a) (i : Nat) (hi : i < 8) :
    used s (a + BitVec.ofNat 64 i) := ⟨a, h, i, hi, rfl⟩

theorem used.area {a : Addr} (h : used s a) : BootPT.area a := by
  obtain ⟨w, hw, i, hi, rfl⟩ := h
  have inside (p : Nat) (hp : p < 67) (j : Fin 512) :
      BootPT.area (SlotMap.cell s p j + BitVec.ofNat 64 i) := by
    obtain ⟨eq,bound⟩ := SlotMap.cell_geometry s hp j
    have lo : 0x1a00000 ≤ (c6iMetalLayout.slotPml4 s).toNat :=
      (c6iMetalLayout_slotTables.2.2.2.2.1 s).1
    unfold BootPT.area
    rw [addr_sum _ _ (by omega)]
    omega
  cases hw <;> exact inside _ (by decide) _

theorem Branch.frame (h : Branch m s) (hf : Frame (used s) m n) : Branch n s :=
  ⟨h.root.frame hf (Entry.byte .root), h.nic.frame hf (Entry.byte .nic),
    h.uart.frame hf (Entry.byte .uart)⟩

theorem Branch.frame_area (h : Branch m s) (hf : Frame BootPT.area m n) : Branch n s :=
  h.frame (hf.mono fun _ hp => hp.area)

private theorem Branch.from_words {i : Fin 512} {k t b c d : Addr}
    (h : Branch m s) (hb : WordAt m (SlotMap.cell s 1 i) b)
    (hc : WordAt m k c) (hd : WordAt m t d)
    (flags : Walk.control b ∧ Walk.control c ∧ UcWalk.leaf d)
    (below : k.toNat + 8 ≤ statusPort.toNat ∧ t.toNat + 8 ≤ statusPort.toNat)
    (indices : v.toNat < 2^32 ∧ v.toNat / 2^30 % 512 = i.val ∧
      4096 * (b.toNat / 4096) + 8 * (v.toNat / 2^21 % 512) = k.toNat ∧
      4096 * (c.toNat / 4096) + 8 * (v.toNat / 4096 % 512) = t.toNat ∧
      (d.toNat - 2^63) / 4096 = v.toNat / 4096) :
    Path m (c6iMetalLayout.slotPml4 s) v v := by
  obtain ⟨cv,eb,ec,ed,eq⟩ := indices
  obtain ⟨cb,cc,cd⟩ := flags
  have align := (c6iMetalLayout_valid.slotPml4InPt s).1.1
  obtain ⟨er,sr⟩ := SlotMap.cell_geometry s (p := 0) (by decide) 0
  obtain ⟨ep,sp⟩ := SlotMap.cell_geometry s (p := 1) (by decide) i
  obtain ⟨ca,el⟩ := SlotSupervisor.link s
  have a0 : slot (c6iMetalLayout.slotPml4 s) (index v 39) = SlotMap.cell s 0 0 :=
    BootPT.slot_at (by omega) (by omega)
  have a1 : slot (SlotMap.link s 1) (index v 30) = SlotMap.cell s 1 i :=
    BootPT.slot_at (by omega) (by omega)
  have a2 : slot b (index v 21) = k := BootPT.slot_at (Nat.lt_trans cb.1 (by decide)) ec
  have a3 : slot c (index v 12) = t := BootPT.slot_at (Nat.lt_trans cc.1 (by decide)) ed
  have dest : target d v = v := by
    apply BitVec.eq_of_toNat_eq
    rw [cd.target_eq,eq]
    omega
  have port : statusPort.toNat = 0xea600005 := rfl
  refine ⟨align,SlotMap.link s 1,b,c,d,?_⟩
  rw [a0,a1,a2,a3]
  exact ⟨h.root,ca,hb,cb,hc,cc,hd,cd,dest,by omega,by omega,below⟩

theorem Branch.path (h : Branch m s) (slots : UcWalk.Slots m) (addr : UcWalk.Mapped v) :
    Path m (c6iMetalLayout.slotPml4 s) v v := by
  rcases addr with ⟨lo,hi⟩ | ⟨lo,hi⟩
  · by_cases first : v.toNat < 0xa8001000
    · exact h.from_words h.nic slots.nicDir slots.nic0 (by unfold Walk.control UcWalk.leaf; decide)
        (by decide) (by simp only [BitVec.reduceToNat]; omega)
    · exact h.from_words h.nic slots.nicDir slots.nic1 (by unfold Walk.control UcWalk.leaf; decide)
        (by decide) (by simp only [BitVec.reduceToNat]; omega)
  · exact h.from_words h.uart slots.uartDir slots.uart0 (by unfold Walk.control UcWalk.leaf; decide)
      (by decide) (by simp only [BitVec.reduceToNat]; omega)

end Kernel.Proofs.Direct.SlotUc
