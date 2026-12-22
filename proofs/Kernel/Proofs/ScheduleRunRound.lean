import Kernel.Proofs.ScheduleRunNext

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_workspace)
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {first n : Nat} {x y z : View} {v i : Fin 16}

def roundSlot (first n : Nat) : Fin 16 :=
  ⟨(first+n)%16, Nat.mod_lt _ (by decide)⟩

theorem roundSlot.start (i : Fin 16) : roundSlot (i.val+1) 0 = successor i := rfl

theorem roundSlot.last (i : Fin 16) : roundSlot (i.val+1) 15 = i :=
  (by decide +kernel : ∀ u : Fin 16, roundSlot (u.val+1) 15 = u) i

theorem roundSlot.distinct {m : Nat} (h : m < n) (lt : n < 16) (first : Nat) :
    roundSlot first m ≠ roundSlot first n := by
  intro eq
  have val := congrArg Fin.val eq
  change (first + m) % 16 = (first + n) % 16 at val
  omega

def scanPC (n : Nat) : Addr := if n = 16 then 0x208606 else 0x208530

structure RoundCursor (first n : Nat) (x : View) : Prop where
  pc : x.pc = scanPC n
  base : x.regs[6] = bump first
  count : x.regs[12] = bump n

theorem RoundCursor.at_test (h : RoundCursor first n x) (lt : n < 16) :
    x.pc = 0x208530 := h.pc.trans (ite_eq_right (Nat.ne_of_lt lt))

theorem RoundCursor.index (h : RoundCursor first n x) :
    scanIndex x = slotNum (roundSlot first n) := by
  have size : ∀ j : Fin 16, (slotNum j).toNat = j.val := by decide +kernel
  apply BitVec.eq_of_toNat_eq
  rw [size,scanIndex,h.base,h.count,bump_add,BitVec.toNat_setWidth,BitVec.toNat_and,
    BitVec.toNat_setWidth,bump,BitVec.toNat_ofNat]
  change (((first+n) % 2^64 % 2^32 &&& (2^4-1)) % 2^64) = (first+n)%16
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem scan_miss (pc : x.pc = 0x2085f0) (state : x.regs[2] = fieldAddr v 688)
    (miss : memLoad x.ram (fieldAddr v 688) 32 ≠ 1) :
    Cert 3 x (fun y => y.pc = 0x2085f9 ∧ KeepsRegs [3] x.regs y.regs ∧ y.ram = x.ram) := by
  apply Cert.atPc pc
  refine Cert.issue ip2085f0 rfl ?_ fun _ => ?_
  · change Inside Inputs (x.regs[2] + 0#64) 4
    rw [state,BitVec.add_zero]
    exact (field_workspace v (off := 688) (n := 4) (by decide)).mono fun _ hp => .inl hp
  change Cert 2 ⟨0x2085f3,x.regs,(cmpSpec (memLoad x.ram (x.regs[2]+0#64) 32)
    1).store x.flags,x.ram⟩ _
  rw [state,BitVec.add_zero]
  have no : condHolds 4 (cmpSpec (memLoad x.ram (fieldAddr v 688) 32) 1) = false :=
    (cmpSpec_ZF _ _).trans (beq_eq_false_iff_ne.mpr miss)
  slot_step ip2085f3 with [Direct.PrepMap.cmov32X,StatusFlags.ofRFLAGS_store,no]
  refine Cert.jcc ip2085f7 0x20860b 0x2085f9 (by decide +kernel) rfl (by decide) rfl ?_
  apply Cert.done
  refine ⟨?_,?_,rfl⟩
  · change (if condHolds 4 (StatusFlags.ofRFLAGS ((cmpSpec
      (memLoad x.ram (fieldAddr v 688) 32) 1).store x.flags))
      then (0x20860b : Addr) else 0x2085f9) = _
    rw [StatusFlags.ofRFLAGS_store,no]
    rfl
  intro j hj away
  simp at away
  simp [Ne.symm away]

theorem count_step (lt : n < 16) :
    (((bump n).setWidth 32 + 1).setWidth 64 = bump (n+1)) ∧
    (if condHolds 5 (cmpSpec ((bump n).setWidth 32 + 1) 16)
      then 0x208530#64 else 0x208606) = scanPC (n+1) :=
  (by decide +kernel : ∀ j : Fin 16,
    (((bump j.val).setWidth 32 + 1).setWidth 64 = bump (j.val+1)) ∧
    (if condHolds 5 (cmpSpec ((bump j.val).setWidth 32 + 1) 16)
      then 0x208530#64 else 0x208606) = scanPC (j.val+1)) ⟨n,lt⟩

theorem scan_increment (pc : x.pc = 0x2085f9) (lt : n < 16)
    (count : x.regs[12] = bump n) :
    Cert 3 x (fun y => y.pc = scanPC (n+1) ∧ y.regs[12] = bump (n+1) ∧
      KeepsRegs [12] x.regs y.regs ∧ y.ram = x.ram) := by
  apply Cert.atPc pc
  slot_step ip2085f9 with [Direct.ProcessRun.inc32X]
  slot_step ip2085fc with [Direct.PrepCert.Form.cmp32X]
  refine Cert.jcc32 ip208600 0x208530 0x208606 (by decide +kernel) rfl (by decide) rfl ?_
  apply Cert.done
  refine ⟨?_,?_,?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store,count]
    exact (count_step lt).2
  · simpa [count] using (count_step lt).1
  intro j hj away
  simp at away
  simp [Ne.symm away]

structure Advanced (first n : Nat) (x y : View) : Prop where
  cursor : RoundCursor first (n+1) y
  sp : y.regs[4] = x.regs[4]
  bp : y.regs[5] = x.regs[5]
  ram : y.ram = x.ram

theorem scan_advance (lt : n < 16) (pc : x.pc = 0x2085f0)
    (base : x.regs[6] = bump first) (count : x.regs[12] = bump n)
    (state : x.regs[2] = fieldAddr v 688) (miss : memLoad x.ram (fieldAddr v 688) 32 ≠ 1) :
    Cert 6 x (Advanced first n x) := by
  apply Cert.bind (m := 3) (scan_miss pc state miss)
  rintro a ⟨ip,keep,mem⟩
  apply (scan_increment ip lt ((keep 12 (by decide) (by decide)).trans count)).weaken
  rintro b ⟨ip',idx,save,ram⟩
  refine ⟨⟨ip',?_,idx⟩,?_,?_,ram.trans mem⟩
  · exact (save 6 (by decide) (by decide)).trans ((keep 6 (by decide) (by decide)).trans base)
  · exact (save 4 (by decide) (by decide)).trans (keep 4 (by decide) (by decide))
  exact (save 5 (by decide) (by decide)).trans (keep 5 (by decide) (by decide))

end Kernel.Proofs.Direct.SlotModel.Schedule
