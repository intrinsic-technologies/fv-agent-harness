import Kernel.Proofs.FsRunReadResume

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Read
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def next (x : View) (i k : Nat) : Addr :=
  if k < length x i then 0x20340b else 0x203451

structure Cursor (x : View) (i : Nat) (s ret d : Addr) (k : Nat) (z : View) : Prop
    extends Work x i s ret d k z where
  ip : z.pc = next x i k
  fit : k ≤ length x i
  off : z.regs[15] = x.regs[6]
  done : z.regs[14] = bump k

variable {x y z : View} {i k : Nat} {s d ret : Addr}

theorem Loop.cursor (h : Loop x i s ret d k z) : Cursor x i s ret d k z :=
  ⟨h.toWork, h.pc.trans (ite_eq_left h.more).symm, Nat.le_of_lt h.more, h.off,h.done⟩

theorem Cursor.loop (h : Cursor x i s ret d k z) (more : k < length x i) :
    Loop x i s ret d k z :=
  ⟨h.toWork, h.ip.trans (ite_eq_left more),h.off,h.done,more⟩

theorem Cursor.end_read (h : Cursor x i s ret d k z) (done : ¬ k < length x i)
    (st : Stack s) (low : ret.toNat < 2^30) : Cert 9 z (Post x i s ret d) := by
  have pc : z.pc = 0x203451 := h.ip.trans (ite_eq_right done)
  have eq := Nat.le_antisymm h.fit (Nat.le_of_not_lt done)
  have work := h.toWork
  rw [eq] at work
  exact finish work pc st low

theorem continue_test (fit : k ≤ length x i) :
    (if condHolds 3#4 (cmpSpec (bump k) (bump (length x i)))
      then 0x203451#64 else 0x20340b#64) = next x i k := by
  have bound := length_bound x i
  change (if !decide ((bump k).toNat < (bump (length x i)).toNat)
    then 0x203451#64 else 0x20340b#64) = _
  rw [bump,bump,addr_nat (by omega),addr_nat bound]
  by_cases lt : k < length x i <;> simp [next,lt]

theorem advance (h : Moved x i s ret d k 0x203403 y) :
    Cert 3 y (Cursor x i s ret d (k+part x i k)) := by
  have fit := (part_bounds h.more).2.2
  apply Cert.atPc h.ip
  slot_step ip203403 with [h.done,h.bytes,bump_add]
  slot_step ip203406 with [h.count]
  refine Cert.jcc ip203409 0x203451 0x20340b (by decide +kernel) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store]
  apply Cert.done
  refine ⟨⟨?_,?_,?_,?_,?_,h.words,h.data⟩,continue_test fit,fit,?_,?_⟩
  · simpa using h.sp
  · simpa using h.bp
  · simpa using h.count
  · simpa using h.base
  · intro j hj free
    have ne : 14 ≠ j := fun eq => free (by simp [changes,eq])
    simpa [ne] using h.rest j hj free
  · simpa using h.off
  · simp

end Kernel.Proofs.Direct.SlotModel.FsRun.Read
