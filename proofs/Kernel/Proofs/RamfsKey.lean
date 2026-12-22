import Kernel.Proofs.RamfsJournalSites
import Kernel.Proofs.RamfsKeyClear
import Kernel.Proofs.RamfsKeyWrite

namespace Kernel.Proofs.Direct.Ramfs
open NicExec (GuardCert)
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 460000

def keyCost : Nat := keyClearCost + (9 + (5*9 + (4 + (4 + 2))))

theorem keyCost_eq : keyCost = 33280 := by decide

structure KeyFile (x y : View) : Prop where
  pc : y.pc = 0x2039f5
  sp : y.regs[4] = 0x123ff90
  bp : y.regs[5] = 0x123ffd0
  si : y.regs[6] = 2
  next : memLoad y.ram 0x4292e0 64 = 4
  high : ∀ j : Nat, ∀ h : j < 32, 16 ≤ j → y.regs[j] = x.regs[j]
  inode : KeyNode y.ram
  size : memLoad y.ram 0x226bb8 64 = 0
  pointers : Bytes y.ram 0x226c18 8192 (fun _ => 0)
  frame : Frame (fun p => ¬ Window 0x123ff80 16 p ∧ ¬ Window 0x123ffa0 8 p ∧
    ¬ Window 0x226bb0 0x2068 p ∧ ¬ Window 0x4292e0 8 p) x.ram y.ram

theorem keyFile {x : View} (pc : x.pc = 0x203920) (sp : x.regs[4] = 0x123ff90)
    (bp : x.regs[5] = 0x123ffd0) (dx : x.regs[2] = 1)
    (num : memLoad x.ram 0x4292e0 64 = 3) (taken : memLoad x.ram 0x224b48 64 = 2)
    (vacant : memLoad x.ram 0x226bb0 64 = 0) : GuardCert keyCost x (KeyFile x) := by
  refine (keyClear pc sp bp dx num taken vacant).bind ?_
  intro a h
  refine (keyWrite h.pc h.bp h.off h.addr h.parent h.num).bind ?_
  rintro b ⟨pb,idx,kb,mb⟩
  have dst := (kb 12 (by decide) (by decide)).trans h.dest
  refine (keyName pb idx dst).bind ?_
  rintro c ⟨pc',_,kc,name,fc⟩
  rw [mb] at fc
  have ac : KeepsRegs [0,1,2] a.regs c.regs :=
    (kb.mono (by decide)).trans (kc.mono (by decide))
  have bx := (ac 3 (by decide) (by decide)).trans h.bx
  have off := (ac 13 (by decide) (by decide)).trans h.off
  have free := (ac 15 (by decide) (by decide)).trans h.free
  refine (keyFinish pc' bx off free).bind ?_
  rintro d ⟨pd,ax,kd,md⟩
  obtain ⟨node,size,pointers,next⟩ := keyInstalled h.filled name fc
  rw [← md] at node size pointers next
  refine (keyGuard pd ax).bind ?_
  rintro e ⟨pe,si,ke,me⟩
  rw [← me] at next
  apply (keyCounter pe next).weaken
  rintro y ⟨py,ry,my⟩
  have ae : KeepsRegs [0,1,2,6] a.regs e.regs :=
    (ac.mono (by decide)).trans ((kd.mono (by decide)).trans (ke.mono (by decide)))
  refine ⟨py,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [ry]
    exact (ae 4 (by decide) (by decide)).trans h.sp
  · rw [ry]
    exact (ae 5 (by decide) (by decide)).trans h.bp
  · rw [ry]
    exact si
  · rw [my]
    exact next
  · intro j hj hi
    rw [ry]
    exact (ae j hj (by simp; omega)).trans (h.high j hj hi)
  · rw [my,me]
    exact node
  · rw [my,me]
    exact size
  · rw [my,me]
    exact pointers
  · rw [my,me,md]
    refine (h.frame.mono ?_).trans (((keyStores_frame _).mono ?_).trans ((fc.mono ?_).trans ?_))
    · exact fun _ hp => ⟨hp.1,hp.2.1,hp.2.2.1⟩
    · unfold Window
      intros
      omega
    · unfold Window
      intros
      omega
    · direct_frame []

end Kernel.Proofs.Direct.Ramfs
