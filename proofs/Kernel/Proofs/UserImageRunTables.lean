import Kernel.Proofs.UserImageRunReturn
import Kernel.Proofs.UserImageRunTableSites
import Kernel.Proofs.UserMapRunLookup

namespace Kernel.Proofs.Direct.UserImage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable SlotMap
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3100000

def pointers (s d : Fin 16) (m : Ram) : Ram :=
  memStore (memStore m 0x123fe70 (table s 35)) 0x123fe80 (c6iMetalLayout.slotPml4 d)

structure Tables (s d : Fin 16) (x y : View) : Prop where
  pc : y.pc = 0x20bc4c
  sp : y.regs[4] = 0x123fe60
  bp : y.regs[5] = 0x123feb0
  base : y.regs[3] = c6iMetalLayout.slotBase d
  src : y.regs[12] = table s 3
  dst : y.regs[13] = table d 3
  limit : y.regs[14] = bump (hugePages s)
  mem : y.ram = pointers s d (stored x)

variable {s d : Fin 16} {x y : View} {m : Ram}

theorem layout_saved (h : UserMap.LayoutWords m) (s : Fin 16) :
    UserMap.LayoutWords (memStore m 0x123fe70 (table s 35)) := by
  apply h.frame
  direct_frame [UserMap.layoutArea]

theorem layout_pointers (h : UserMap.LayoutWords m) (s d : Fin 16) :
    UserMap.LayoutWords (pointers s d m) := by
  apply h.frame
  direct_frame [pointers,UserMap.layoutArea]

theorem setup_tables (h : Entry s d x) (pre : Scanned s d x y) (fit : Fits x.ram s d) :
    Cert 16 y (Tables s d x) := by
  have rootIn := SlotInit.slot_input d
  have baseIn := UserMap.field_inputs (a := 0x20d020#64) d (by decide) (by decide)
  have layout := stored_layout (x := x) h.layout
  have root : memLoad (memStore (stored x) 0x123fe70#64 (table s 35))
      (0x20d120#64 + BitVec.ofNat 64 (8*d.val)) 64 = c6iMetalLayout.slotPml4 d :=
    ((layout_saved layout s).slot d).read
  have base : memLoad (memStore (memStore (stored x) 0x123fe70#64 (table s 35))
      0x123fe80#64 (c6iMetalLayout.slotPml4 d))
      (0x20d020#64 + BitVec.ofNat 64 (8*d.val)) 64 = c6iMetalLayout.slotBase d :=
    ((layout_pointers layout s d).base d).read
  have lowS := SlotInit.high s (p := 3) (by decide)
  have lowD := SlotInit.high d (p := 3) (by decide)
  simp [table] at lowS lowD
  apply Cert.atPc (pre.pass fit)
  image_src_small [pre.bp,pre.ptr,pre.root,pre.high,pre.mem,lowS,SlotInit.shr_z,SlotInit.test_z]
  image_dst_small [pre.index,SlotInit.slot_add,root,lowD]
  image_dst_keep [pre.bp,pre.high,lowD,SlotInit.shr_z,SlotInit.test_z]
  image_dst_base [pre.bp,pre.index,UserMap.base_address,base]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [pre.sp,pre.bp,pre.src,pointers,table]

end Kernel.Proofs.Direct.UserImage
