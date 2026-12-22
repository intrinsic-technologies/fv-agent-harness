import Kernel.Proofs.UserImageRunLoopSites
import Kernel.Proofs.UserImageRunLeaves

namespace Kernel.Proofs.Direct.UserImage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable SlotMap
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

structure SmallRegs (s d : Fin 16) (i : Nat) (x : View) : Prop where
  sp : x.regs[4] = 0x123fe60
  bp : x.regs[5] = 0x123feb0
  base : x.regs[3] = small d i
  src : x.regs[12] = table s 3
  dst : x.regs[13] = table d 3
  limit : x.regs[14] = bump (hugePages s)
  index : x.regs[15] = bump i

structure LargeRegs (s d : Fin 16) (i : Nat) (x : View) : Prop where
  sp : x.regs[4] = 0x123fe60
  bp : x.regs[5] = 0x123feb0
  base : x.regs[13] = large d i
  src : x.regs[0] = table s 35
  dst : x.regs[1] = table d 35
  limit : x.regs[14] = bump (hugePages s)
  index : x.regs[3] = bump i

def smallPc (i : Nat) : Addr := if i = 16384 then 0x20bca9 else 0x20bc73
def largePc (i : Nat) : Addr := if i = 16384 then 0x20bd7d else 0x20bd03

variable {s d : Fin 16} {x y : View} {i : Nat}

theorem leaf_branch (hi : i ≤ 16384) (done back : Addr) :
    (if condHolds 4#4 (cmpSpec (bump i) 16384#64) then done else back) =
    (if i = 16384 then done else back) := by
  have hb := bump_branch (limit := 16384) i hi (by decide) back done
  rw [← hb]
  change (if (bump i - 16384#64 == 0) then done else back) =
    (if !(bump i - 16384#64 == 0) then back else done)
  cases (bump i - 16384#64 == 0) <;> rfl

theorem small_next (s : Fin 16) (i : Nat) : small s i + 4096#64 = small s (i+1) := by
  unfold small
  rw [BitVec.add_assoc,Nat.mul_add,Nat.mul_one]
  exact congrArg (c6iMetalLayout.slotBase s + ·) (bump_add _ _)

theorem large_next (s : Fin 16) (i : Nat) : large s i + 0x200000#64 = large s (i+1) := by
  unfold large
  rw [BitVec.add_assoc,Nat.add_mul,Nat.one_mul,← Nat.add_assoc]
  exact congrArg (c6iMetalLayout.slotBase s + ·) (bump_add _ _)

theorem SmallRegs.tail (r : SmallRegs s d i x) (hi : i < 16384) (pc : x.pc = 0x20bc60) :
    Cert 4 x (fun y => y.pc = smallPc (i+1) ∧ SmallRegs s d (i+1) y ∧ y.ram = x.ram) := by
  apply Cert.atPc pc
  image_small_tail [r.index,r.base,bump_next,small_next]
  apply Cert.done
  refine ⟨leaf_branch hi _ _,⟨?_,?_,?_,?_,?_,?_,?_⟩,rfl⟩
  all_goals simp [r.sp,r.bp,r.src,r.dst,r.limit]

theorem LargeRegs.tail (r : LargeRegs s d i x) (hi : i < 16384) (pc : x.pc = 0x20bcf0) :
    Cert 4 x (fun y => y.pc = largePc (i+1) ∧ LargeRegs s d (i+1) y ∧ y.ram = x.ram) := by
  apply Cert.atPc pc
  image_large_tail [r.index,r.base,bump_next,large_next]
  apply Cert.done
  refine ⟨leaf_branch hi _ _,⟨?_,?_,?_,?_,?_,?_,?_⟩,rfl⟩
  all_goals simp [r.sp,r.bp,r.src,r.dst,r.limit]

end Kernel.Proofs.Direct.UserImage
