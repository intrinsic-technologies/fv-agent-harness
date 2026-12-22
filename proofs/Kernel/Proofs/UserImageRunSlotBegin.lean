import Kernel.Proofs.UserImageRunSlotScan

namespace Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace UserImage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable SlotMap
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Kernel.Proofs.Direct.UserImage (Scanned Fits Tables stored stored_layout layout_saved layout_pointers pointers Begin savedSmall small)
variable {s d : Fin 16} {x y : View} {i : Nat} {m : Ram} {v : Addr}

theorem setup_tables (h : Kernel.Proofs.Direct.UserImage.Entry s d x) (pre : Scanned s d x y) (fit : Fits x.ram s d) :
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
  slot_step ip20bc02 with [pre.bp,pre.ptr,pre.root,pre.high,pre.mem,lowS,SlotInit.shr_z,SlotInit.test_z]
  · slot_guard [pre.bp]
  slot_step ip20bc06 with [pre.bp,pre.ptr,pre.root,pre.high,pre.mem,lowS,SlotInit.shr_z,SlotInit.test_z]
  slot_step ip20bc0e with [pre.bp,pre.ptr,pre.root,pre.high,pre.mem,lowS,SlotInit.shr_z,SlotInit.test_z]
  slot_step ip20bc11 with [pre.bp,pre.ptr,pre.root,pre.high,pre.mem,lowS,SlotInit.shr_z,SlotInit.test_z]
  slot_step ip20bc15 with [pre.bp,pre.ptr,pre.root,pre.high,pre.mem,lowS,SlotInit.shr_z,SlotInit.test_z]
  slot_step ip20bc18 with [pre.bp,pre.ptr,pre.root,pre.high,pre.mem,lowS,SlotInit.shr_z,SlotInit.test_z]
  slot_step ip20bc1b with [pre.bp,pre.ptr,pre.root,pre.high,pre.mem,lowS,SlotInit.shr_z,SlotInit.test_z]
  slot_step ip20bc1f with [pre.index,SlotInit.slot_add,root,lowD]
  · slot_guard [pre.index,SlotInit.slot_add]
  slot_step ip20bc27 with [pre.index,SlotInit.slot_add,root,lowD]
  slot_step ip20bc2e with [pre.index,SlotInit.slot_add,root,lowD]
  slot_step ip20bc31 with [pre.index,SlotInit.slot_add,root,lowD]
  slot_step ip20bc35 with [pre.bp,pre.high,lowD,SlotInit.shr_z,SlotInit.test_z]
  · slot_guard [pre.bp]
  slot_step ip20bc39 with [pre.bp,pre.high,lowD,SlotInit.shr_z,SlotInit.test_z]
  slot_step ip20bc3d with [pre.bp,pre.high,lowD,SlotInit.shr_z,SlotInit.test_z]
  slot_step ip20bc40 with [pre.bp,pre.high,lowD,SlotInit.shr_z,SlotInit.test_z]
  slot_step ip20bc44 with [pre.bp,pre.index,UserMap.base_address,base]
  · slot_guard [pre.index,UserMap.base_address]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [pre.sp,pre.bp,pre.src,pointers,table]

theorem Tables.beginLoop (t : Tables s d x y) : Cert 3 y (Begin s d x) := by
  apply Cert.atPc t.pc
  slot_step ip20bc4c with [PrepCert.Form.xor32X]
  slot_step ip20bc4f with [t.bp]
  · slot_guard [t.bp]
  refine Cert.jump ip20bc53 0x20bc73 (by decide +kernel) (by decide) rfl ?_
  apply Cert.done
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,rfl,?_⟩
  all_goals simp [t.sp,t.bp,t.base,t.src,t.dst,t.limit,t.mem,savedSmall,small,bump]

end UserImage

slot_rule UserImage.SmallRegs.tail
slot_rule UserImage.LargeRegs.tail

end Kernel.Proofs.Direct.SlotModel
