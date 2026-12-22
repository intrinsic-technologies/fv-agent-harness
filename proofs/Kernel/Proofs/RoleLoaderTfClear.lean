import Kernel.Proofs.RoleLoaderMapCalls

namespace Kernel.Proofs.Direct.RoleLoader
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def TfKeep (i : Fin 16) (p : Addr) :=
  ¬ Window 0x123fef0 16 p ∧ ¬ Window (tf i).toNat 176 p

structure TfCall (i : Fin 16) (x y : View) : Prop where
  pc : y.pc = 0x206ef0
  sp : y.regs[4] = 0x123fef8
  bp : y.regs[5] = 0x123ff40
  bx : y.regs[3] = proc i
  entry : y.regs[14] = memLoad x.ram 0x123ff50 64
  info : y.regs[15] = 0x123ff50
  dst : y.regs[7] = tf i
  byte : y.regs[6] = 0
  len : y.regs[2] = bump 176
  mem : y.ram = memStore x.ram 0x123fef8 0x2017ca#64

structure TfCleared (i : Fin 16) (x z : View) : Prop where
  pc : z.pc = 0x2017ca
  regs : StackRegs i 0x123fef0 z
  entry : z.regs[14] = memLoad x.ram 0x123ff50 64
  info : z.regs[15] = 0x123ff50
  zero : Bytes z.ram (tf i).toNat 176 (fun _ => 0)
  frame : Frame (TfKeep i) x.ram z.ram

variable {i : Fin 16} {x y z : View} {p : Addr}

theorem tf_nat (i : Fin 16) : (tf i).toNat = (proc i).toNat + 512 :=
  addr_sum (proc i) 512 (by have := proc_nat i; omega)

theorem TfCall.caller (h : TfCall i x y) : Fill.Caller 0x123fef0 0x2017ca (tf i) 176 y := by
  refine ⟨h.pc,h.sp,h.dst,h.len,fun _ => (proc_inside i).sub 512 176 (by decide),
    by direct_bounds,?_,by decide,?_⟩
  · intro _
    have := proc_nat i
    have := tf_nat i
    unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · rw [h.mem]
    exact word64_at _ _ _

theorem TfCall.cleared (h : TfCall i x y) (out : Fill.Post 0x123fef0 0x2017ca (tf i) 176 y z) :
    TfCleared i x z := by
  refine ⟨out.pc,⟨out.sp,(out.regs 5 (by decide) (by decide)).trans h.bp,
    (out.regs 3 (by decide) (by decide)).trans h.bx⟩,
    (out.regs 14 (by decide) (by decide)).trans h.entry,
    (out.regs 15 (by decide) (by decide)).trans h.info,?_,?_⟩
  · simpa [Fill.value,h.byte] using out.filled
  · refine Frame.trans (m' := y.ram) ?_ (out.frame.mono ?_)
    · rw [h.mem]
      refine Frame.afterWrite _ _ _ (Frame.refl _) (by decide) ?_
      intro p hp lo hi
      have := hp.1
      simp only [BitVec.reduceToNat] at lo hi
      unfold Window at this
      omega
    · intro p hp
      refine ⟨hp.2,?_⟩
      have := hp.1
      unfold Window at this ⊢
      simp only [BitVec.reduceToNat]
      omega

def clearTfCost := 7 + (5 + Fill.cost 176)

end Kernel.Proofs.Direct.RoleLoader
