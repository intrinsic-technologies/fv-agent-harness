import Kernel.Proofs.RamfsJournalSites
import Kernel.Proofs.RamfsKeySearch

namespace Kernel.Proofs.Direct.Ramfs
open NicExec (GuardCert)
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 460000

structure KeyCleared (x y : View) : Prop where
  pc : y.pc = 0x203959
  sp : y.regs[4] = 0x123ff90
  bp : y.regs[5] = 0x123ffd0
  bx : y.regs[3] = 2
  dest : y.regs[12] = 0x226bd8
  off : y.regs[13] = 0x40d0
  addr : y.regs[14] = 0x226bb0
  free : y.regs[15] = 0
  high : ∀ j : Nat, ∀ h : j < 32, 16 ≤ j → y.regs[j] = x.regs[j]
  parent : memLoad y.ram 0x123ffa0 64 = 1
  num : memLoad y.ram 0x4292e0 64 = 3
  filled : Bytes y.ram 0x226bb0 0x2068 (fun _ => 0)
  frame : Frame (fun p => ¬ Window 0x123ff80 16 p ∧ ¬ Window 0x123ffa0 8 p ∧
    ¬ Window 0x226bb0 0x2068 p) x.ram y.ram

def keyClearCost : Nat := 14 + (4 + (5 + Fill.cost 0x2068))

theorem keyClear {x : View} (pc : x.pc = 0x203920) (sp : x.regs[4] = 0x123ff90)
    (bp : x.regs[5] = 0x123ffd0) (dx : x.regs[2] = 1)
    (num : memLoad x.ram 0x4292e0 64 = 3) (taken : memLoad x.ram 0x224b48 64 = 2)
    (vacant : memLoad x.ram 0x226bb0 64 = 0) :
    GuardCert keyClearCost x (KeyCleared x) := by
  refine (keySkip pc bp dx taken).bind ?_
  rintro a ⟨pa,bx,dest,ka,ma⟩
  have free : memLoad a.ram 0x226bb0 64 = 0 := by
    rw [ma,read_past _ _ _ _ _ (by decide)]
    exact vacant
  refine (keySelect pa bx free).bind ?_
  rintro b ⟨pb,off,zero,kb,mb⟩
  have ab : KeepsRegs [3,12,13,15] x.regs b.regs := ka.trans (kb.mono (by decide))
  have stack := (ab 4 (by decide) (by decide)).trans sp
  refine (keyCall pb stack off).bind ?_
  rintro c ⟨call,addr,value,kc,mc⟩
  apply (ColdGuard.Fill.run call (by direct_off_mac) (fun _ => by direct_off_mac)).weaken
  intro y p
  have byregs : KeepsRegs [0,1,2,4,6,7,14] b.regs y.regs :=
    (kc.mono (by decide)).trans (p.regs.mono (by decide))
  have unchanged : KeepsRegs [0,1,2,3,4,6,7,12,13,14,15] x.regs y.regs :=
    (ab.mono (by decide)).trans (byregs.mono (by decide))
  have after : Frame (fun q => ¬ Window 0x123ff80 16 q ∧ ¬ Window 0x226bb0 0x2068 q)
      (memStore x.ram 0x123ffa0 1#64) y.ram := by
    rw [← ma,← mb]
    refine Frame.trans (m' := c.ram) ?_ (p.frame.mono ?_)
    · rw [mc]
      direct_frame []
    · intro q h
      exact ⟨h.2,fun w => h.1 ⟨w.1,by have h' : q.toNat < 0x123ff80 + 8 := w.2; omega⟩⟩
  refine ⟨p.pc,p.sp,(unchanged 5 (by decide) (by decide)).trans bp,
    (byregs 3 (by decide) (by decide)).trans ((kb 3 (by decide) (by decide)).trans bx),
    (byregs 12 (by decide) (by decide)).trans ((kb 12 (by decide) (by decide)).trans dest),
    (byregs 13 (by decide) (by decide)).trans off,
    (p.regs 14 (by decide) (by decide)).trans addr,
    (byregs 15 (by decide) (by decide)).trans zero,?_,?_,?_,?_,?_⟩
  · intro j hj hi
    exact unchanged j hj (by simp; omega)
  · rw [after.load (a := 0x123ffa0) (n := 64) (by simp [Inside,Window]; intros; omega)]
    exact word64_at _ _ _
  · rw [after.load (a := 0x4292e0) (n := 64) (by simp [Inside,Window]; intros; omega)]
    rw [read_past _ _ _ _ _ (by decide)]
    exact num
  · have h := p.filled
    rw [value] at h
    exact h
  · refine Frame.trans ?_ (after.mono fun _ h => ⟨h.1,h.2.2⟩)
    exact away _ 0x123ffa0 _ (by decide) fun _ w h => h.2.1 w

end Kernel.Proofs.Direct.Ramfs
