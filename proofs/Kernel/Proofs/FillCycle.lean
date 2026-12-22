import Kernel.Proofs.FillSites
import Kernel.Proofs.Loop

namespace Kernel.Proofs.Direct.Fill
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem extend {m : Ram} {a : Addr} {i : Nat} {f : Nat → UInt8}
    (last : a.toNat + i < 2^64) (old : Bytes m a.toNat i f) :
    Bytes (memStore m (a+bump i) (f i).toBitVec) a.toNat (i+1) f := by
  have addr : (a+bump i).toNat = a.toNat + i := addr_sum _ _ (by omega)
  apply Bytes.append
  · refine old.frame (P := Window a.toNat i)
      (Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_) (by omega) (fun _ p => p)
    intro p h lo hi
    unfold Window at h
    omega
  · intro j hj
    have eq : j = 0 := by omega
    subst j
    have write := memStore_getElem?_self m (a+bump i) (f i).toBitVec (by decide) 0 (by decide)
    rw [Nat.add_zero,BitVec.ofNat_add,BitVec.ofNat_toNat]
    simp [storedByte,bump] at write
    exact write

def next (n i : Nat) : Addr := if i = n then 0x206f0c else 0x206f00

def away (a : Addr) (n : Nat) (p : Addr) := ¬ Window a.toNat n p

def value (x : View) : UInt8 := UInt8.ofBitVec (x.regs[6].setWidth 8)

structure Loop (x : View) (s a : Addr) (n i : Nat) (y : View) : Prop where
  pc : y.pc = next n i
  ptr : y.regs[0] = a
  index : y.regs[1] = if n = 0 then x.regs[1] else bump i
  len : y.regs[2] = bump n
  sp : y.regs[4] = s
  regs : KeepsRegs [0,1,4,5] x.regs y.regs
  flags : ∃ f : StatusFlags, y.flags = f.store x.flags
  exit : 0 < i → y.flags = (cmpSpec (bump n) (bump i)).store x.flags
  empty : n = 0 → ∃ af, y.flags = (testSpec af 0#64 0#64).store x.flags
  filled : Bytes y.ram a.toNat i (fun _ => value x)
  frame : Frame (away a n) (memStore x.ram s x.regs[5]) y.ram

variable {x y : View} {s a : Addr} {n i : Nat}

theorem reversed (hi : i ≤ n) (hn : n < 2^64) :
    (if condHolds 5 (cmpSpec (bump n) (bump i)) then 0x206f00#64 else 0x206f0c) =
    next n i := by
  have eq : condHolds 5 (cmpSpec (bump n) (bump i)) =
      condHolds 5 (cmpSpec (bump i) (bump n)) := by rw [neq_branch,neq_branch,Bool.beq_comm]
  rw [eq]
  exact bump_branch _ hi hn _ _

theorem cycle (safe : Inside Workspace a n) (hi : i < n)
    (h : Loop x s a n i y) : Cert 4 y (Loop x s a n (i+1)) := by
  have pc : y.pc = 0x206f00 := h.pc.trans (by simp [next,Nat.ne_of_lt hi])
  have bound := safe.1
  have index : y.regs[1] = bump i := h.index.trans (ite_eq_right (by omega))
  have src := h.regs 6 (by decide) (by decide)
  have write : Inside Workspace (a+bump i) 1 := safe.sub i 1 hi
  apply Cert.atPc pc
  fill_cycle [h.ptr,index,h.len,src,bump_next]
  apply Cert.done
  obtain ⟨f,eq⟩ := h.flags
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,by omega,?_,?_⟩
  · exact reversed hi (by omega)
  · simp [h.ptr]
  · simp [show n ≠ 0 by omega]
  · simp [h.len]
  · simp [h.sp]
  · intro j hj keep
    have ne : 1 ≠ j := fun e => keep (by simp [e])
    simp [ne]
    exact h.regs j hj keep
  · rw [eq,Form.overwrite]
    exact ⟨_,rfl⟩
  · intro _
    rw [eq,Form.overwrite]
  · exact extend (a := a) (f := fun _ => value x) (i := i) (by omega) h.filled
  · have addr : (a+bump i).toNat = a.toNat + i := addr_sum _ _ (by omega)
    exact Frame.afterWrite _ (a+bump i) (value x).toBitVec h.frame (by omega)
      fun _ out lo up => out (by unfold Window; omega)

end Kernel.Proofs.Direct.Fill
