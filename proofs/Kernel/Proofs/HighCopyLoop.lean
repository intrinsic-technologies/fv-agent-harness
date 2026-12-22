import Kernel.Proofs.PrepCopyBus
import Kernel.Proofs.HighCopyReturn

namespace Kernel.Proofs.Direct.HighCopy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

abbrev cost := PrepCopy.Bus.cost
abbrev Loop (x : View) (s dst d a : Addr) (n : Nat) :=
  PrepCopy.Loop x s dst d a n false 0x206e70 0x206e80

structure Post (s ret dst d a : Addr) (n : Nat) (x y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = s+16
  ptr : y.regs[0] = dst
  regs : KeepsRegs [0,1,4,7] x.regs y.regs
  copied : PrepCopy.Copied x.ram y.ram d a n
  frame : Frame (outside s d n) x.ram y.ram
  keep : ∀ p, (peek x.ram p).isSome → (peek y.ram p).isSome

variable {s ret dst d a : Addr} {n i : Nat} {x y : View}

theorem copy_log {p : Addr} {v : UInt8} (loop : Loop x s dst d a n i y)
    (hi : i < n) (present : (peek x.ram (a+bump i)).isSome)
    (mem : (p,v) ∈ (Write.store (d+bump i) (memLoad y.ram (a+bump i) 8)).journal) :
    p = d+bump i ∧ peek x.ram (a+bump i) = some v := by
  obtain ⟨j,hj,rfl,rfl⟩ := (BusMemory.entry_iff _ _ _ _).mp mem
  have zero : j = 0 := by omega
  subst j
  rw [storedByte_memLoad _ _ 0 (by decide)]
  simp only [BitVec.add_zero]
  refine ⟨trivial,?_⟩
  change peek x.ram (a+bump i) = some ((peek y.ram (a+bump i)).getD 0)
  rw [loop.mem.unread i hi (by simp [PrepCopy.completed])]
  cases e : peek x.ram (a+bump i) with
  | none => rw [e] at present; contradiction
  | some _ => rfl

theorem copy_tail (sep : Separate d n a n) (bound : n < 2^64)
    (hi : i < n) (loop : Loop x s dst d a n i y) :
    Cert 3 ⟨0x206e78, Vector.set y.regs 7 ((memLoad y.ram (a+bump i) 8).setWidth 64),
      y.flags,memStore y.ram (d+bump i) (memLoad y.ram (a+bump i) 8)⟩
      (Loop x s dst d a n (i+1)) := by
  have idx : y.regs[1] = bump i := loop.idx.trans (ite_eq_right (by omega))
  have len : y.regs[2] = bump n := loop.len
  obtain ⟨hd,ha,disj⟩ := sep
  have ord : PrepCopy.Ordered false d a n := by
    simp only [PrepCopy.Ordered,Bool.false_eq_true,ite_false]
    omega
  have st := loop.mem.step hd ha ord hi (i := i) rfl
  reg_step PrepCopy.Bus.ip206e78 with [idx,bump_next]
  byte_step PrepCopy.Bus.ip206e7b with [len,bump_next]
  direct_jcc PrepCopy.Bus.ip206e7e to 0x206e70 else 0x206e80
  apply Cert.done
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact PrepCopy.forward_branch _ _ hi bound
  · simp [loop.ptr]
  · simp [show n ≠ 0 by omega]
  · simp [len]
  · simp [loop.sp]
  · intro j hj keep
    have nc : 1 ≠ j := fun e => keep (by simp [e])
    have di : 7 ≠ j := fun e => keep (by simp [e])
    simp [nc,di]
    exact loop.regs j hj keep
  · exact st

theorem copy_restore (stack : Inside Workspace s 16) (target : ret.toNat < 2^30)
    (disjoint : n ≠ 0 → Separate s 16 d n) (fetch : memLoad x.ram (s+8) 64 = ret)
    (len : x.regs[2] = bump n) (loop : Loop x s dst d a n n y) :
    Cert 2 y (Post s ret dst d a n x) := by
  apply (PrepCopy.Bus.restore stack target disjoint fetch loop).weaken
  rintro z ⟨post,rdx,_⟩
  refine ⟨post.pc,post.sp,post.ptr,?_,post.copied,post.frame,post.present⟩
  intro j hj keep
  by_cases h : j = 2
  · subst j
    exact rdx.trans len.symm
  simp at keep
  obtain ⟨na,nc,sp,di⟩ := keep
  exact post.regs j hj (by simp [h,na,nc,sp,di])

end Kernel.Proofs.Direct.HighCopy
