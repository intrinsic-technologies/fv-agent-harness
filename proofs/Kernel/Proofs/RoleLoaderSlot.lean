import Kernel.Proofs.RoleLoaderLateSites
import Kernel.Proofs.UserMapRunLayout
import Kernel.Proofs.SlotEntry

namespace Kernel.Proofs.Direct.RoleLoader
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure SlotResult (i : Fin 16) (x y : View) : Prop where
  pc : y.pc = 0x200e68
  sp : y.regs[4] = 0x123ff60
  root : y.regs[0] = c6iMetalLayout.slotPml4 i
  regs : KeepsRegs [0,4] x.regs y.regs
  mem : y.ram = memStore x.ram 0x123ff50 x.regs[5]

variable {x y : View} {i : Fin 16}

theorem slot_read (layout : UserMap.LayoutWords x.ram) (i : Fin 16) :
    memLoad (memStore x.ram 0x123ff50#64 x.regs[5])
      (0x20d120#64 + BitVec.ofNat 64 (8*i.val)) 64 = c6iMetalLayout.slotPml4 i := by
  rw [read_past _ _ _ _ _ ?_]
  · exact (layout.slot i).read
  unfold Separate
  rw [addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)]
  simp only [BitVec.reduceToNat]
  omega

theorem slot_pml4 (pc : x.pc = 0x2050b0) (sp : x.regs[4] = 0x123ff58)
    (arg : x.regs[7] = bump i.val) (ret : memLoad x.ram 0x123ff58 64 = 0x200e68)
    (layout : UserMap.LayoutWords x.ram) : Cert 6 x (SlotResult i x) := by
  have input := SlotInit.slot_input i
  have low := SlotInit.move_low (k := i.val) (by omega)
  have fetch : memLoad x.ram 0x123ff58#64 64 = 0x200e68#64 := ret
  apply Cert.atPc pc
  loader_slot_entry [sp,arg,low]
  loader_slot_read [SlotInit.slot_add,slot_read (x := x) layout i]
  direct_step ip2050be
  · direct_bounds
  direct_return ip2050bf to 0x200e68 with [fetch]
  apply Cert.done
  refine ⟨rfl,by simp,by simp,?_,rfl⟩
  intro j hj free
  simp at free
  by_cases bp : j = 5
  · subst j; simp (disch := decide) [read_back]
  · simp (disch := first | omega | decide) [read_back]

theorem SlotResult.frame (h : SlotResult i x y) :
    Frame (fun p => ¬ Window 0x123ff50 8 p) x.ram y.ram := by
  rw [h.mem]
  exact Frame.afterWrite _ _ _ (Frame.refl _) (by decide) fun _ hp l u => hp ⟨l,u⟩

end Kernel.Proofs.Direct.RoleLoader
