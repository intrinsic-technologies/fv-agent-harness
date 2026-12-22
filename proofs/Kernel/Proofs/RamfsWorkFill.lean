import Kernel.Proofs.RamfsJournalSites
import Kernel.Proofs.RamfsWorkSearch

namespace Kernel.Proofs.Direct.Ramfs
open NicExec (GuardCert)
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {x y z : View}

structure WorkFilled (x y : View) : Prop where
  pc : y.pc = 0x203a39
  sp : y.regs[4] = 0x123ff90
  bp : y.regs[5] = 0x123ffd0
  bx : y.regs[3] = 3
  dest : y.regs[12] = 0x228c40
  off : y.regs[13] = 0x6138
  base : y.regs[14] = 0x228c18
  found : y.regs[15] = 0
  high : ∀ j : Nat, ∀ h : j < 32, 16 ≤ j → y.regs[j] = x.regs[j]
  saved : memLoad y.ram 0x123ffa0 64 = 2
  num : memLoad y.ram 0x4292e0 64 = 4
  zero : Bytes y.ram 0x228c18 0x2068 (fun _ => 0)
  frame : Frame (fun p => ¬ Window 0x123ff80 16 p ∧ ¬ Window 0x123ffa0 8 p ∧
    ¬ Window 0x228c18 0x2068 p) x.ram y.ram

theorem workFilled (num : memLoad x.ram 0x4292e0 64 = 4) (a : WorkCalling x y)
    (b : Fill.Post 0x123ff80 0x203a39 0x228c18 0x2068 y z) : WorkFilled x z := by
  have frame : Frame (fun p => ¬ Window 0x123ff80 16 p ∧ ¬ Window 0x123ffa0 8 p ∧
      ¬ Window 0x228c18 0x2068 p) x.ram z.ram := by
    refine Frame.trans (m' := y.ram) ?_ (b.frame.mono ?_)
    · rw [a.mem]
      direct_frame [workStack,workSpill]
    · intro p hp
      exact ⟨hp.2.2,fun w => hp.1 ⟨w.1,by have hi : p.toNat < 0x123ff80 + 8 := w.2; omega⟩⟩
  refine ⟨b.pc,b.sp,(b.regs 5 (by decide) (by decide)).trans a.bp,
    (b.regs 3 (by decide) (by decide)).trans a.bx,
    (b.regs 12 (by decide) (by decide)).trans a.dest,
    (b.regs 13 (by decide) (by decide)).trans a.off,
    (b.regs 14 (by decide) (by decide)).trans a.base,
    (b.regs 15 (by decide) (by decide)).trans a.found,?_,?_,?_,?_,frame⟩
  · intro j hj hi
    exact (b.regs j hj (by simp; omega)).trans (a.high j hj hi)
  · rw [b.frame.load (a := 0x123ffa0) (n := 64) ?_,a.mem]
    · direct_readback [workStack,workSpill]
    · simp [Inside,Fill.outside,Fill.away,Window]
      intros
      omega
  · refine (frame.load ?_).trans num
    simp [Inside,Window]
    intros
    omega
  · have h := b.filled
    rw [a.zero] at h
    exact h

theorem workFill (num : memLoad x.ram 0x4292e0 64 = 4) (h : WorkFree x y) :
    GuardCert (5 + Fill.cost 0x2068) y (WorkFilled x) :=
  (workCall h).bind fun _ a => (ColdGuard.Fill.run a.call (by direct_off_mac) (fun _ => by direct_off_mac)).weaken fun _ b => workFilled num a b

end Kernel.Proofs.Direct.Ramfs
