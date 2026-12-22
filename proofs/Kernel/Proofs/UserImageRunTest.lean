import Kernel.Proofs.UserImageRunMasks

namespace Kernel.Proofs.Direct.UserImage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable SlotMap
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

variable {s d : Fin 16} {x : View} {i : Nat} {v : Addr}

def clearAt (m : Ram) (d : Fin 16) (p i : Nat) : Ram := memStore m (flat d p i) 0#64

theorem SmallRegs.test (r : SmallRegs s d i x) (ne : s ≠ d) (hi : i < 16384)
    (pc : x.pc = 0x20bc73) (w : WordAt x.ram (flat s 3 i) v)
    (target : Addr) (branch : ∀ af, (if condHolds 4#4 (testSpec af (v.setWidth 8) 1#8)
      then 0x20bc60#64 else 0x20bc86#64) = target) :
    Cert 4 x (fun y => y.pc = target ∧ SmallRegs s d i y ∧ y.regs[6] = v ∧
      y.ram = clearAt x.ram d 3 i) := by
  have dest := flat_valid d (.inl rfl) hi
  have src : Inside Inputs (flat s 3 i) 8 := (flat_valid s (.inl rfl) hi).mono fun _ => .inl
  have rd := (w.past _ 0#64 (flat_apart ne (.inl rfl) hi)).read
  unfold flat at dest src rd
  apply Cert.atPc pc
  image_small_load [r.src,r.dst,r.index,scaled]
  reg_step ip20bc80 with [PrepCert.Form.testByteX]
  image_small_test []
  apply Cert.done
  refine ⟨?_,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,rfl⟩
  · rw [rd]; exact branch _
  all_goals simp [r.sp,r.bp,r.base,r.src,r.dst,r.limit,r.index,rd]

theorem huge_guard (s : Fin 16) (hi : i < 16384) :
    (if condHolds 3#4 (cmpSpec (bump i) (bump (hugePages s)))
      then 0x20bcf0#64 else 0x20bd10#64) =
    (if i < hugePages s then 0x20bd10#64 else 0x20bcf0#64) := by
  change (if !decide ((bump i).toNat < (bump (hugePages s)).toNat) then _ else _) = _
  have bound := hugePages_bound s
  unfold bump
  rw [addr_nat (by omega),addr_nat (by omega)]
  by_cases h : i < hugePages s <;> simp [h]

theorem LargeRegs.guard (r : LargeRegs s d i x) (hi : i < 16384) (pc : x.pc = 0x20bd03) :
    Cert 3 x (fun y => y.pc = (if i < hugePages s then 0x20bd10 else 0x20bcf0) ∧
      LargeRegs s d i y ∧ y.ram = clearAt x.ram d 35 i) := by
  have dest := flat_valid d (.inr rfl) hi
  unfold flat at dest
  apply Cert.atPc pc
  image_large_guard [r.dst,r.index,r.limit,scaled]
  apply Cert.done
  exact ⟨huge_guard s hi,⟨r.sp,r.bp,r.base,r.src,r.dst,r.limit,r.index⟩,rfl⟩

theorem LargeRegs.test (r : LargeRegs s d i x) (hi : i < hugePages s)
    (pc : x.pc = 0x20bd10) (w : WordAt x.ram (flat s 35 i) v)
    (target : Addr) (branch : ∀ af, (if condHolds 4#4 (testSpec af (v.setWidth 8) 1#8)
      then 0x20bcf0#64 else 0x20bd1a#64) = target) :
    Cert 3 x (fun y => y.pc = target ∧ LargeRegs s d i y ∧ y.regs[15] = v ∧
      y.ram = x.ram) := by
  have src : Inside Inputs (flat s 35 i) 8 :=
    (flat_valid s (.inr rfl) (Nat.lt_of_lt_of_le hi (hugePages_bound s))).mono fun _ => .inl
  have rd := w.read
  unfold flat at src rd
  apply Cert.atPc pc
  image_large_load [r.src,r.index,scaled,rd]
  reg_step ip20bd14 with [PrepCert.Form.testByteX]
  image_large_test []
  apply Cert.done
  refine ⟨branch _,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,rfl⟩
  all_goals simp [r.sp,r.bp,r.base,r.src,r.dst,r.limit,r.index]

end Kernel.Proofs.Direct.UserImage
