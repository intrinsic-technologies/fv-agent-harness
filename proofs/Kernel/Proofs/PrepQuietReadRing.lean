import Kernel.Proofs.PrepQuietReadGuard

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Transport
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000
open Kernel.Proofs.Direct.PrepCopy.Pipe (delta countAddr headAddr consume consumeRam)
local notation "lm" => KernelLinkMap.pinned

structure Buffered (file : Bool) (i : Fin 16) (s ret ptr len : Addr) (x y : View) : Prop where
  pc : y.pc = copyPC file
  src : Source x.ram i s x.regs[2] len y
  bx : y.regs[3] = len
  ptrReg : y.regs[12] = ptr
  words : Direct.UserCopy.Words (s+8) ret x y.ram

variable {s ret ptr len : Addr} {x y z : View} {i p : Fin 16} {n : Nat}

theorem amount_pos (nz : x.regs[1] ≠ 0) (ne : available x.ram p ≠ 0) :
    0 < amount x p := by
  have len : x.regs[1].toNat ≠ 0 := fun eq => nz (BitVec.eq_of_toNat_eq eq)
  unfold amount count
  omega

theorem amount_le (x : View) (p : Fin 16) : amount x p ≤ 4096 := by
  unfold amount count
  omega

theorem Stack.words_nat (st : Stack s) : (s+8).toNat = s.toNat+8 := by
  have := st.hi
  exact addr_sum _ 8 (by omega)

end Kernel.Proofs.Direct.SlotModel.SysRead
