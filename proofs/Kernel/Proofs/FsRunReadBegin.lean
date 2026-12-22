import Kernel.Proofs.FsRunReadRestore
import Kernel.Proofs.FsRunReadClamp

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Read
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def fileByte (m : Ram) (i pos : Nat) : UInt8 :=
  let b := inoBlk m i (pos/4096)
  if b = 0 then 0 else (peek m (blockPa b + bump (pos%4096))).getD 0

def outside (s d : Addr) (k : Nat) (a : Addr) :=
  ¬ Window s.toNat 72 a ∧ ¬ Window d.toNat k a

structure Data (x : View) (i : Nat) (s d : Addr) (k : Nat) (m : Ram) : Prop where
  copied : ∀ j, j < k → peek m (d+bump j) = some (fileByte x.ram i (x.regs[6].toNat+j))
  frame : Frame (outside s d k) x.ram m
  keep : ∀ p, (peek x.ram p).isSome → (peek m p).isSome

structure Post (x : View) (i : Nat) (s ret d : Addr) (z : View) : Prop
    extends Data x i s d (length x i) z.ram where
  pc : z.pc = ret
  sp : z.regs[4] = s+80
  ax : z.regs[0] = bump (length x i)
  regs : KeepsRegs [0,1,2,4,6,7] x.regs z.regs

abbrev changes : List Nat := [0,1,2,3,4,5,6,7,12,13,14,15]

structure Work (x : View) (i : Nat) (s ret d : Addr) (k : Nat) (y : View) : Prop where
  sp : y.regs[4] = s+16
  bp : y.regs[5] = s+64
  count : y.regs[3] = bump (length x i)
  base : y.regs[13] = bump (8296*i)
  rest : KeepsRegs changes x.regs y.regs
  words : Words x s ret y.ram
  data : Data x i s d k y.ram

structure Loop (x : View) (i : Nat) (s ret d : Addr) (k : Nat) (y : View) : Prop
    extends Work x i s ret d k y where
  pc : y.pc = 0x20340b
  off : y.regs[15] = x.regs[6]
  done : y.regs[14] = bump k
  more : k < length x i

variable {x y z : View} {i k : Nat} {s ret d : Addr}

theorem Clamped.work (h : Clamped x s i y) (st : Stack s)
    (target : memLoad x.ram (s+72) 64 = ret) : Work x i s ret d 0 y := by
  refine ⟨h.sp,h.bp,h.count,h.base,h.rest.mono ?_,?_,?_⟩
  · intro a ha; simp [changes] at ha ⊢; omega
  · rw [h.ram]; exact st.words target
  · rw [h.ram]
    refine ⟨fun _ hi => by omega,(saved_frame x st).mono ?_,?_⟩
    · intro a g w
      exact g.1 (by unfold Window at w ⊢; omega)
    · intro p hp
      unfold saved
      iterate 8 apply memStore_isSome
      exact hp

theorem Work.regs (h : Work x i s ret d k y) (r : Returned x y s ret z) :
    KeepsRegs [0,1,2,4,6,7] x.regs z.regs := by
  intro j hj free
  by_cases a : j = 3
  · subst j; exact r.bx
  by_cases b : j = 5
  · subst j; exact r.bp
  by_cases c : j = 12
  · subst j; exact r.r12
  by_cases f : j = 13
  · subst j; exact r.r13
  by_cases g : j = 14
  · subst j; exact r.r14
  by_cases i' : j = 15
  · subst j; exact r.r15
  simp at free
  exact (r.rest j hj (by simp; omega)).trans (h.rest j hj (by simp [changes]; omega))

theorem finish (h : Work x i s ret d (length x i) y) (pc : y.pc = 0x203451)
    (st : Stack s) (low : ret.toNat < 2^30) : Cert 9 y (Post x i s ret d) := by
  refine (restore pc h.sp st low h.words).weaken ?_
  intro z r
  refine ⟨?_,r.pc,r.sp,r.ax.trans h.count,h.regs r⟩
  rw [r.ram]
  exact h.data

theorem empty (h : Clamped x s i y) (st : Stack s) (low : ret.toNat < 2^30)
    (target : memLoad x.ram (s+72) 64 = ret) (zero : length x i = 0) :
    Cert 9 y (Post x i s ret d) := by
  apply finish _ (h.pc.trans (ite_eq_left zero)) st low
  rw [zero]
  exact h.work st target

theorem open_file (st : Stack s) (hi : i < 256) (pc : x.pc = 0x203380)
    (sp : x.regs[4] = s+72) (arg : x.regs[7].setWidth 32 = BitVec.ofNat 32 i) :
    Cert (14 + if eof x i then 1 else 5) x (Clamped x s i) :=
  (start st hi pc sp arg).bind (fun _ h => clamp h)

theorem begin_loop (h : Clamped x s i y) (st : Stack s)
    (target : memLoad x.ram (s+72) 64 = ret) (more : 0 < length x i) :
    Cert 3 y (Loop x i s ret d 0) := by
  have w := h.work (d := d) st target
  have off := h.rest 6 (by decide) (by decide)
  apply Cert.atPc (h.pc.trans (ite_eq_right (Nat.ne_of_gt more)))
  slot_step ip2033be with [off]
  slot_step ip2033c1 with [Direct.PrepCert.Form.xor32X]
  refine Cert.jump ip2033c4 0x20340b (by decide) (by decide) rfl ?_
  apply Cert.done
  refine ⟨⟨?_,?_,?_,?_,?_,w.words,w.data⟩,rfl,?_,?_,more⟩
  · simpa using w.sp
  · simpa using w.bp
  · simpa using w.count
  · simpa using w.base
  · intro j hj free
    have a : 15 ≠ j := fun eq => free (by simp [changes,eq])
    have b : 14 ≠ j := fun eq => free (by simp [changes,eq])
    simpa [a,b] using w.rest j hj free
  · simp
  · simp [bump]

end Kernel.Proofs.Direct.SlotModel.FsRun.Read
