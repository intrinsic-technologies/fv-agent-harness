import Kernel.Proofs.UserMapRunWrapper
import Kernel.Proofs.UserMapRunSmall
import Kernel.Proofs.UserMapRunLookupSites
import Kernel.Proofs.UserImageRunCapacity
import Kernel.Proofs.SlotEntry
import Kernel.Proofs.SlotLocate

namespace Kernel.Proofs.Direct.UserMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

instance (va : Addr) : Decidable (Small va) := by unfold Small; infer_instance

structure LookupFrame (sp : Addr) (x y : View) : Prop where
  rsp : y.regs[4] = sp - 8#64
  regs : KeepsRegs [0,1,2,4,5,6,7,8,9] x.regs y.regs
  mem : y.ram = memStore x.ram (sp - 8#64) x.regs[5]

structure Bounds (s : Fin 16) (va sp : Addr) (x y : View) : Prop extends LookupFrame sp x y where
  base : y.regs[1] = c6iMetalLayout.slotBase s
  size : y.regs[2] = bump (c6iMetalLayout.slotSize s)
  addr : y.regs[6] = va

structure Selected (s : Fin 16) (va sp : Addr) (x y : View) : Prop extends Bounds s va sp x y where
  pc : y.pc = if Small va then 0x207bb3 else 0x207c2e
  slot : y.regs[0] = bump s.val

variable {s : Fin 16} {va sp ret : Addr} {x y z : View}

theorem base_address (s : Fin 16) :
    (bump s.val <<< 3) + 0x20d020#64 = 0x20d020#64 + BitVec.ofNat 64 (8*s.val) := by
  rw [scaled,BitVec.add_comm]

theorem small_branch (va : Addr) :
    (if condHolds 5#4 (cmpSpec (va >>> 26) 64#64) then 0x207c2e#64 else 0x207bb3#64) =
      (if Small va then 0x207bb3 else 0x207c2e) := by
  have eq : (va >>> 26) = 64#64 ↔ Small va := by
    rw [addr_eq,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    unfold Small
    simp only [BitVec.reduceToNat]
    omega
  have ne : condHolds 5#4 (cmpSpec (va >>> 26) 64#64) = !((va >>> 26) == 64#64) :=
    neq_branch _ _
  by_cases h : Small va
  · rw [ne,eq.mpr h,ite_eq_left h]; rfl
  · rw [ne,beq_eq_false_iff_ne.mpr (mt eq.mp h),ite_eq_right h]; rfl

theorem lookup_select (h : TranslateCaller s va sp ret x) :
    Cert 9 x (Selected s va sp x) := by
  have low : (x.regs[7].setWidth 32).setWidth 64 = bump s.val := by
    rw [h.index,UserImage.slot_cast]
  have stack := h.stack
  have baseIn := field_inputs (a := 0x20d020#64) s (by decide) (by decide)
  have sizeIn := UserImage.size_input s
  have data := h.layout.frame (h.save_frame.mono h.data)
  have base : memLoad (memStore x.ram (sp-8#64) x.regs[5])
      (0x20d020#64 + BitVec.ofNat 64 (8*s.val)) 64 = c6iMetalLayout.slotBase s :=
    (data.base s).read
  have size : memLoad (memStore x.ram (sp-8#64) x.regs[5])
      (0x20d0a0#64 + BitVec.ofNat 64 (8*s.val)) 64 = bump (c6iMetalLayout.slotSize s) :=
    (data.size s).read
  apply Cert.atPc h.pc
  lookup_begin [h.rsp,h.arg,low,base_address,UserImage.size_address,base,size]
  apply Cert.done
  refine ⟨⟨⟨?_,?_,rfl⟩,?_,?_,?_⟩,?_,?_⟩
  · simp
  · intro j hj free
    simp at free
    simp (disch := omega)
  · simp
  · simp
  · simpa using h.arg
  · exact small_branch va
  · simp

theorem LookupFrame.frame (f : LookupFrame sp x y) (h : Lookup s va sp ret x) :
    Frame (offStack sp) x.ram y.ram := by
  rw [f.mem]; exact h.save_frame

theorem LookupFrame.slot (f : LookupFrame sp x y) (h : Lookup s va sp ret x) :
    memLoad y.ram (0x20d120#64 + BitVec.ofNat 64 (8*s.val)) 64 =
      c6iMetalLayout.slotPml4 s :=
  ((h.layout.frame ((f.frame h).mono h.data)).slot s).read

theorem LookupFrame.tables (f : LookupFrame sp x y) (h : Lookup s va sp ret x) :
    Frame (SlotInit.pages s) x.ram y.ram := (f.frame h).mono h.pages

end Kernel.Proofs.Direct.UserMap
