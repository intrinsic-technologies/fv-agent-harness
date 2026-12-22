import Kernel.Proofs.UcWalkFields
import Kernel.Proofs.BootPaths
import Kernel.Proofs.MemoryMask

namespace Kernel.Proofs.Direct.UcWalk
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Walk
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

structure Slots (m : Ram) : Prop where
  nic0 : WordAt m 0x1a03000 0x80000000a800007b
  nic1 : WordAt m 0x1a03008 0x80000000a800107b
  uart0 : WordAt m 0x1a08000 0x80000000ea60007b
  nicDir : WordAt m 0x1a06a00 0x1a03023
  uartDir : WordAt m 0x1a07a98 0x1a08023
  nicPtr : WordAt m 0x1a01010 0x1a06023
  uartPtr : WordAt m 0x1a01018 0x1a07023

def Mapped (v : Addr) : Prop :=
  (0xa8000000 ≤ v.toNat ∧ v.toNat < 0xa8002000) ∨
  (0xea600000 ≤ v.toNat ∧ v.toNat < 0xea601000)

variable {m r : Ram} {v : Addr}

theorem Mapped.device (h : Mapped v) : Cache.device v := by
  unfold Mapped at h
  unfold Cache.device
  omega

theorem Slots.frame (h : Slots m) (hf : Frame BootPT.area m r) : Slots r := by
  refine ⟨h.nic0.frame hf ?_,h.nic1.frame hf ?_,h.uart0.frame hf ?_,
    h.nicDir.frame hf ?_,h.uartDir.frame hf ?_,h.nicPtr.frame hf ?_,h.uartPtr.frame hf ?_⟩
  all_goals
    intro i hi
    unfold BootPT.area
    rw [addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)]
    simp only [BitVec.reduceToNat]
    omega

private theorem from_words {j k t b c d : Addr} (boot : BootPT.Ready m)
    (hb : WordAt m j b) (hc : WordAt m k c) (hd : WordAt m t d)
    (flags : control b ∧ control c ∧ leaf d)
    (below : j.toNat + 8 ≤ statusPort.toNat ∧ k.toNat + 8 ≤ statusPort.toNat ∧
      t.toNat + 8 ≤ statusPort.toNat)
    (indices : v.toNat < 2^32 ∧
      0x1a01000 + 8 * (v.toNat / 2^30 % 512) = j.toNat ∧
      4096 * (b.toNat / 4096) + 8 * (v.toNat / 2^21 % 512) = k.toNat ∧
      4096 * (c.toNat / 4096) + 8 * (v.toNat / 4096 % 512) = t.toNat ∧
      (d.toNat - 2^63) / 4096 = v.toNat / 4096) :
    Path m 0x1a00000 v v := by
  obtain ⟨cv,eb,ec,ed,eq⟩ := indices
  obtain ⟨cb,cc,cd⟩ := flags
  have a0 : slot 0x1a00000 (index v 39) = 0x1a00000 :=
    BootPT.slot_at (by decide) (by simp only [BitVec.reduceToNat]; omega)
  have a1 : slot 0x1a01023 (index v 30) = j := BootPT.slot_at (by decide) eb
  have a2 : slot b (index v 21) = k := BootPT.slot_at (Nat.lt_trans cb.1 (by decide)) ec
  have a3 : slot c (index v 12) = t := BootPT.slot_at (Nat.lt_trans cc.1 (by decide)) ed
  have dest : target d v = v := by
    apply BitVec.eq_of_toNat_eq
    rw [cd.target_eq,eq]
    omega
  refine ⟨by decide,0x1a01023,b,c,d,?_⟩
  rw [a0,a1,a2,a3]
  exact ⟨boot.low.1,by unfold Walk.control; decide,hb,cb,hc,cc,hd,cd,dest,
    by decide,below⟩

theorem Slots.bar0 (h : Slots m) (boot : BootPT.Ready m)
    (lo : 0xa8000000 ≤ v.toNat) (hi : v.toNat < 0xa8002000) :
    Path m 0x1a00000 v v := by
  by_cases first : v.toNat < 0xa8001000
  · exact from_words boot h.nicPtr h.nicDir h.nic0 (by unfold Walk.control leaf; decide)
      (by decide) (by simp only [BitVec.reduceToNat]; omega)
  · exact from_words boot h.nicPtr h.nicDir h.nic1 (by unfold Walk.control leaf; decide)
      (by decide) (by simp only [BitVec.reduceToNat]; omega)

theorem Slots.uart (h : Slots m) (boot : BootPT.Ready m)
    (lo : 0xea600000 ≤ v.toNat) (hi : v.toNat < 0xea601000) :
    Path m 0x1a00000 v v :=
  from_words boot h.uartPtr h.uartDir h.uart0 (by unfold Walk.control leaf; decide)
    (by decide) (by simp only [BitVec.reduceToNat]; omega)

theorem Slots.path (h : Slots m) (boot : BootPT.Ready m) (addr : Mapped v) :
    Path m 0x1a00000 v v :=
  addr.elim (fun hv => h.bar0 boot hv.1 hv.2) (fun hv => h.uart boot hv.1 hv.2)

end Kernel.Proofs.Direct.UcWalk
