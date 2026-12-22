import Kernel.Proofs.UserImageRunSlotScan

namespace Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace UserImage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable SlotMap
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Kernel.Proofs.Direct.UserImage (SmallRegs LargeRegs clearAt flat flat_apart hugePages hugePages_bound)
variable {s d : Fin 16} {x y : View} {i : Nat} {m : Ram} {v : Addr}

theorem SmallRegs.test (r : SmallRegs s d i x) (ne : s ≠ d) (hi : i < 16384)
    (pc : x.pc = 0x20bc73) (w : WordAt x.ram (flat s 3 i) v)
    (target : Addr) (branch : ∀ af, (if condHolds 4#4 (testSpec af (v.setWidth 8) 1#8)
      then 0x20bc60#64 else 0x20bc86#64) = target) :
    Cert 4 x (fun y => y.pc = target ∧ SmallRegs s d i y ∧ y.regs[6] = v ∧
      y.ram = clearAt x.ram d 3 i) := by
  have dest := flat_valid d (.inl rfl) hi
  have src : Inside Inputs (flat s 3 i) 8 := (flat_valid s (.inl rfl) hi).mono fun _ => Workspace.input
  have rd := (w.past _ 0#64 (flat_apart ne (.inl rfl) hi)).read
  unfold flat at dest src rd
  apply Cert.atPc pc
  slot_step ip20bc73 with [r.src,r.dst,r.index,scaled]
  · slot_guard []
  slot_step ip20bc7c with [r.src,r.dst,r.index,scaled]
  · slot_guard []
  slot_step ip20bc80 with [PrepCert.Form.testByteX]
  refine Cert.jcc ip20bc84 0x20bc60 0x20bc86 (by decide +kernel) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  apply Cert.done
  refine ⟨?_,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,rfl⟩
  · rw [rd]; exact branch _
  all_goals simp [r.sp,r.bp,r.base,r.src,r.dst,r.limit,r.index,rd]

theorem LargeRegs.test (r : LargeRegs s d i x) (hi : i < hugePages s)
    (pc : x.pc = 0x20bd10) (w : WordAt x.ram (flat s 35 i) v)
    (target : Addr) (branch : ∀ af, (if condHolds 4#4 (testSpec af (v.setWidth 8) 1#8)
      then 0x20bcf0#64 else 0x20bd1a#64) = target) :
    Cert 3 x (fun y => y.pc = target ∧ LargeRegs s d i y ∧ y.regs[15] = v ∧
      y.ram = x.ram) := by
  have src : Inside Inputs (flat s 35 i) 8 :=
    (flat_valid s (.inr rfl) (Nat.lt_of_lt_of_le hi (hugePages_bound s))).mono fun _ => Workspace.input
  have rd := w.read
  unfold flat at src rd
  apply Cert.atPc pc
  slot_step ip20bd10 with [r.src,r.index,scaled,rd]
  · slot_guard []
  slot_step ip20bd14 with [PrepCert.Form.testByteX]
  refine Cert.jcc ip20bd18 0x20bcf0 0x20bd1a (by decide +kernel) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  apply Cert.done
  refine ⟨branch _,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,rfl⟩
  all_goals simp [r.sp,r.bp,r.base,r.src,r.dst,r.limit,r.index]

end UserImage

slot_rule UserImage.LargeRegs.guard

end Kernel.Proofs.Direct.SlotModel
