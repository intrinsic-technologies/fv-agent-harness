import Kernel.Proofs.ScheduleRunSelectSites

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum slot_stride)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y : View} {i : Fin 16}

theorem slot_low (i : Fin 16) :
    ((slotNum i).setWidth 32).setWidth 64 = slotNum i :=
  (by decide +kernel : ∀ j : Fin 16,
    ((slotNum j).setWidth 32).setWidth 64 = slotNum j) i

theorem slot_found (i : Fin 16) : condHolds 5
    (cmpSpec ((slotNum i).setWidth 32) 0xffffffff) = true :=
  (by decide +kernel : ∀ j : Fin 16, condHolds 5
    (cmpSpec ((slotNum j).setWidth 32) 0xffffffff) = true) i

structure SelectedIndex (i : Fin 16) (x y : View) : Prop where
  pc : y.pc = 0x201f53
  idx : y.regs[14] = slotNum i
  sp : y.regs[4] = x.regs[4]
  tf : y.regs[3] = x.regs[3]
  mem : y.ram = x.ram

theorem take_slot (pc : x.pc = 0x201f43) (pick : x.regs[0] = slotNum i) :
    Cert 3 x (SelectedIndex i x) := by
  apply Cert.atPc pc
  slot_step ip201f43 with [Direct.PrepCert.Form.move32X,pick,slot_low]
  slot_step ip201f46 with [pick]
  refine Cert.jcc ip201f49 0x201f53 0x201f4b (by decide +kernel) rfl (by decide) rfl ?_
  apply Cert.done
  refine ⟨?_,?_,?_,?_,rfl⟩
  · change (if condHolds 5 (StatusFlags.ofRFLAGS
      ((cmpSpec ((slotNum i).setWidth 32) 0xffffffff).store x.flags))
      then (0x201f53 : Addr) else 0x201f4b) = _
    rw [StatusFlags.ofRFLAGS_store,slot_found]
    rfl
  · simp
  · simp
  · simp

structure NoPick (x y : View) : Prop where
  pc : y.pc = 0x201f4b
  sp : y.regs[4] = x.regs[4]
  tf : y.regs[3] = x.regs[3]
  mem : y.ram = x.ram

theorem no_slot (pc : x.pc = 0x201f43) (pick : x.regs[0].setWidth 32 = 0xffffffff) :
    Cert 3 x (NoPick x) := by
  apply Cert.atPc pc
  slot_step ip201f43 with [Direct.PrepCert.Form.move32X,pick]
  slot_step ip201f46 with [pick]
  refine Cert.jcc ip201f49 0x201f53 0x201f4b (by decide +kernel) rfl (by decide) rfl ?_
  apply Cert.done
  refine ⟨?_,by simp,by simp,rfl⟩
  change (if condHolds 5 (StatusFlags.ofRFLAGS
    ((cmpSpec 0xffffffff#32 0xffffffff).store x.flags))
    then (0x201f53 : Addr) else 0x201f4b) = _
  rw [StatusFlags.ofRFLAGS_store]
  rfl

def owner (m : Ram) : BitVec 32 := memLoad m 0x20d1f8 32

structure OwnerLoaded (i : Fin 16) (x y : View) : Prop where
  pc : y.pc = 0x201f63
  ax : y.regs[0] = (owner x.ram).setWidth 64
  off : y.regs[12] = stride i
  idx : y.regs[14] = slotNum i
  sp : y.regs[4] = x.regs[4]
  tf : y.regs[3] = x.regs[3]
  mem : y.ram = x.ram

theorem load_owner (h : SelectedIndex i x y) : Cert 3 y (OwnerLoaded i x) := by
  apply Cert.atPc h.pc
  slot_step ip201f53 with [Direct.PrepCert.Form.move32X,h.idx,slot_low]
  slot_step ip201f56 with [slot_stride]
  slot_step ip201f5d with []
  · exact fpuOwner.mono fun _ hp => hp.input
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,h.mem⟩
  · simp [owner,h.mem]
  · simp
  · simpa using h.idx
  · simpa using h.sp
  · simpa using h.tf

structure OwnerTest (i : Fin 16) (x y : View) : Prop where
  pc : y.pc = if owner x.ram == (slotNum i).setWidth 32 then 0x201f97 else 0x201f68
  ax : y.regs[0] = (owner x.ram).setWidth 64
  off : y.regs[12] = stride i
  idx : y.regs[14] = slotNum i
  sp : y.regs[4] = x.regs[4]
  tf : y.regs[3] = x.regs[3]
  mem : y.ram = x.ram

theorem owner_compare (h : OwnerLoaded i x y) : Cert 2 y (OwnerTest i x) := by
  apply Cert.atPc h.pc
  slot_step ip201f63 with [Direct.PrepMap.cmpReg32X]
  refine Cert.jcc ip201f66 0x201f97 0x201f68 (by decide +kernel) rfl (by decide) rfl ?_
  apply Cert.done
  refine ⟨?_,h.ax,h.off,h.idx,h.sp,h.tf,h.mem⟩
  change (if condHolds 4 (StatusFlags.ofRFLAGS
    ((cmpSpec (y.regs[0].setWidth 32) (y.regs[14].setWidth 32)).store y.flags))
    then (0x201f97 : Addr) else 0x201f68) = _
  have eq (a b : BitVec 32) : condHolds 4 (cmpSpec a b) = (a == b) := cmpSpec_ZF a b
  rw [StatusFlags.ofRFLAGS_store,eq,h.ax,h.idx]
  simp

theorem test_owner (h : SelectedIndex i x y) : Cert 5 y (OwnerTest i x) :=
  Cert.bind (m := 2) (load_owner h) fun _ g => owner_compare g

end Kernel.Proofs.Direct.SlotModel.Schedule
