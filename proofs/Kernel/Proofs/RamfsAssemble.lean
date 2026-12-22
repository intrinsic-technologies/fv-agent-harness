import Kernel.Proofs.RamfsState

namespace Kernel.Proofs.Direct.Ramfs
open NicExec (GuardCert)
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {x a b c d : View} {len : Nat}

private theorem Caller.zero (h : Caller len x) (off : Nat) (bound : off+8 ≤ 0x206800) :
    memLoad x.ram (bump (0x222ae0+off)) 64 = 0 :=
  (Allocation.zero_field (width := 64) (offset := off) h.nodes bound).ram (by decide)

theorem nextSecret (h : Caller len x) (e : Entry x a) : GuardCert secretCost a (Secret a) := by
  apply secret e.pc e.sp e.bp e.bx e.dest e.next
  refine (e.frame.load ?_).trans (h.zero 0x2068 (by decide))
  simp [Inside, Window] <;> intros <;> omega

theorem nextKey (h : Caller len x) (e : Entry x a) (s : Secret a b) :
    GuardCert keyCost b (KeyFile b) := by
  apply keyFile s.pc s.sp s.bp s.dx s.next s.inode.id
  refine (s.frame.load ?_).trans ((e.frame.load ?_).trans (h.zero 0x40d0 (by decide)))
  all_goals simp [Inside, Window] <;> intros <;> omega

theorem nextWork (h : Caller len x) (e : Entry x a) (s : Secret a b) (k : KeyFile b c) :
    GuardCert workCost c (WorkDir c) := by
  refine workDir k.pc k.sp k.bp k.si k.next ((k.frame.load ?_).trans s.inode.id) k.inode.id ?_
  · simp [Inside, Window] <;> intros <;> omega
  refine (k.frame.load ?_).trans ((s.frame.load ?_).trans
    ((e.frame.load ?_).trans (h.zero 0x6138 (by decide))))
  all_goals simp [Inside, Window] <;> intros <;> omega

structure Published (len : Nat) (x d : View) : Prop where
  pc : d.pc = 0x203ad7
  sp : d.regs[4] = 0x123ff90
  bp : d.regs[5] = 0x123ffd0
  si : d.regs[6] = 2
  high : ∀ j : Nat, ∀ h : j < 32, 16 ≤ j → d.regs[j] = x.regs[j]
  length : memLoad d.ram 0x123ff98 64 = bump len
  saved : Saved x d.ram
  root : Root d.ram
  secret : SecretNode d.ram
  key : KeyNode d.ram
  work : WorkNode d.ram
  maps : Allocation.Maps 0 d.ram
  size : memLoad d.ram 0x226bb8 64 = 0
  next : memLoad d.ram 0x4292e0 64 = 5
  hint : memLoad d.ram 0x4292e8 64 = 0
  published : memLoad d.ram 0x4292f0 32 = 3
  rest : Bytes d.ram 0x22ac80 0x1fe660 (fun _ => 0)
  frame : Frame intact x.ram d.ram

theorem publish (h : Caller len x) (e : Entry x a) (s : Secret a b)
    (k : KeyFile b c) (w : WorkDir c d) : Published len x d := by
  have saved : Saved x a.ram :=
    ⟨e.savedBX,e.saved12,e.saved13,e.saved14,e.saved15,e.savedBP,e.ret⟩
  have fixed : Frame (fun p => ¬ Window 0x123ff80 96 p ∧
      ¬ Window 0x222ae0 0x81a0 p ∧ ¬ Window 0x4292e0 20 p) x.ram d.ram := by
    refine (e.frame.mono ?_).trans ((s.frame.mono ?_).trans
      ((k.frame.mono ?_).trans (w.frame.mono ?_)))
    all_goals intro p hp; unfold Window at hp ⊢; omega
  have suffix : Bytes x.ram 0x22ac80 0x1fe660 (fun _ => 0) := by
    intro i hi
    change peek _ (BitVec.ofNat 64 (0x222ae0+0x81a0+i)) = _
    rw [Nat.add_assoc]
    exact h.nodes _ (by omega)
  refine ⟨w.pc,w.sp,w.bp,w.si,?_,?_,saved.frame ?_,e.root.frame ?_,s.inode.frame ?_,
    k.inode.frame ?_,w.inode,Allocation.Maps.zero ?_ ?_,?_,w.next,?_,w.published,
    suffix.frame fixed (by decide) ?_,fixed.mono fun _ i => ⟨i.1,i.2.1,i.2.2.1⟩⟩
  · intro j hj lo
    exact (w.high j hj lo).trans ((k.high j hj lo).trans
      ((s.high j hj lo).trans (e.high j hj lo)))
  · refine (w.frame.load ?_).trans ((k.frame.load ?_).trans
      ((s.frame.load ?_).trans (e.len.trans h.bx)))
    all_goals simp [Inside,Window] <;> intros <;> omega
  · refine (s.frame.mono ?_).trans ((k.frame.mono ?_).trans (w.frame.mono ?_))
    all_goals intro p hp; unfold Window at hp ⊢; omega
  · refine (s.frame.mono ?_).trans ((k.frame.mono ?_).trans (w.frame.mono ?_))
    all_goals intro p hp; unfold Window at hp ⊢; omega
  · refine (k.frame.mono ?_).trans (w.frame.mono ?_)
    all_goals intro p hp; unfold Window at hp ⊢; omega
  · apply w.frame.mono
    intro p hp; unfold Window at hp ⊢; omega
  · refine h.bitmap.frame fixed (by decide) ?_
    intro p hp; unfold Window at hp ⊢; omega
  · refine k.pointers.frame w.frame (by decide) ?_
    intro p hp; unfold Window at hp ⊢; omega
  · refine (w.frame.load ?_).trans k.size
    simp [Inside,Window] <;> intros <;> omega
  · refine (w.frame.load ?_).trans ((k.frame.load ?_).trans ((s.frame.load ?_).trans e.hint))
    all_goals simp [Inside,Window] <;> intros <;> omega
  · intro p hp; unfold Window at hp ⊢; omega

end Kernel.Proofs.Direct.Ramfs
