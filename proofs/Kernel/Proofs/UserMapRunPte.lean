import Kernel.Proofs.UserMapRunLookup
import Kernel.Proofs.UserMapRunClear

namespace Kernel.Proofs.Direct.UserMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open SlotMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {s : Fin 16} {va sp ret : Addr} {x y : View}

theorem Small.page_number (h : Small va) :
    (0xffffffff00000000#64 + va) >>> 12 = bump ((va.toNat - 0x100000000) / 4096) := by
  have sub : 0xffffffff00000000#64 + va = va - 0x100000000#64 := by bv_kernel
  have lo : 0x100000000#64 ≤ va := h.left
  rw [sub,addr_eq,BitVec.toNat_ushiftRight,BitVec.toNat_sub_of_le lo,Nat.shiftRight_eq_div_pow,
    bump,addr_nat (by omega)]
  rw [addr_nat (by omega)]

theorem Small.pte_addr (h : Small va) (s : Fin 16) :
    c6iMetalLayout.slotPml4 s + 0x3000#64 +
      (((0xffffffff00000000#64 + va) >>> 12) <<< 3) = pte s va := by
  rw [h.page_number,scaled,h.index,pte,leaf_address s (by omega) (by have := h.dir_lt; omega),
    Nat.add_sub_cancel_left]
  rfl

theorem Small.pte_area (h : Small va) (s : Fin 16) : Inside (SlotInit.pages s) (pte s va) 8 :=
  SlotInit.cell_inside s (p := 3+(dir va).val) (by have := h.dir_lt; omega) (idx va)

theorem Small.pte_write (h : Small va) (s : Fin 16) : Inside Workspace (pte s va) 8 :=
  SlotInit.cell_valid s (p := 3+(dir va).val) (by have := h.dir_lt; omega) (idx va)

structure Loaded (s : Fin 16) (va sp : Addr) (x y : View) : Prop extends Bounds s va sp x y where
  pc : y.pc = 0x207bf4
  full : y.regs[0] = memLoad x.ram (pte s va) 64
  low : y.regs[7] = ((memLoad x.ram (pte s va) 64).setWidth 32).setWidth 64

theorem load_pte (h : TranslateCaller s va sp ret x) (a : Selected s va sp x y)
    (small : Small va) : Cert 13 y (Loaded s va sp x) := by
  have pc : y.pc = 0x207bb3 := a.pc.trans (ite_eq_left small)
  have input := SlotInit.slot_input s
  have entry : Inside Inputs (pte s va) 8 := (small.pte_write s).mono fun _ => .inl
  have root := a.toLookupFrame.slot h.toLookup
  have rd : memLoad y.ram (pte s va) 64 = memLoad x.ram (pte s va) 64 :=
    (a.tables h.toLookup).load (small.pte_area s)
  have low := SlotInit.high s (p := 3) (by decide)
  simp [table] at low
  apply Cert.atPc pc
  lookup_pte [a.slot,a.addr,SlotInit.slot_add,root,low,SlotInit.test_z,small.pte_addr,rd]
  apply Cert.done
  refine ⟨⟨⟨?_,?_,a.mem⟩,?_,?_,?_⟩,rfl,?_,?_⟩
  · simpa using a.rsp
  · intro j hj free
    have eq := a.regs j hj free
    simp at free
    simp (disch := omega) [eq]
  · simpa using a.base
  · simpa using a.size
  · simpa using a.addr
  · simp
  · simp

end Kernel.Proofs.Direct.UserMap
