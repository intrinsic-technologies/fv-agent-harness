import Kernel.Proofs.RamfsJournalSites
import Kernel.Proofs.RamfsWorkFill
import Kernel.Proofs.RamfsWorkWrite

namespace Kernel.Proofs.Direct.Ramfs
open NicExec (GuardCert)
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

def workCost : Nat := (4 + (10 + (10 + 4))) + ((5 + Fill.cost 0x2068) + (10 + (5 * 4 + 8)))

theorem workCost_eq : workCost = 33264 := by decide

structure WorkDir (x y : View) : Prop where
  pc : y.pc = 0x203ad7
  sp : y.regs[4] = 0x123ff90
  bp : y.regs[5] = 0x123ffd0
  si : y.regs[6] = 2
  next : memLoad y.ram 0x4292e0 64 = 5
  published : memLoad y.ram 0x4292f0 32 = 3
  high : ∀ j : Nat, ∀ h : j < 32, 16 ≤ j → y.regs[j] = x.regs[j]
  inode : WorkNode y.ram
  frame : Frame (fun p => ¬ Window 0x123ff80 16 p ∧ ¬ Window 0x123ffa0 8 p ∧
    ¬ Window 0x228c18 0x2068 p ∧ ¬ Window 0x4292e0 8 p ∧ ¬ Window 0x4292f0 4 p)
    x.ram y.ram

variable {x y z t : View}

theorem workFinish (a : WorkFilled x y) (keep : KeepsRegs [0,1] y.regs z.regs)
    (name : Bytes z.ram 0x228c40 4 (fun i => fixedAt (bump (0x20c02d+i))))
    (f : Frame (fun p => ¬ Window 0x228c40 4 p) (workHeader y.ram) z.ram)
    (b : WorkPublished z t) : WorkDir x t := by
  have regs : KeepsRegs [0,1,6] y.regs t.regs :=
    (keep.mono (by simp)).trans (b.keep.mono (by simp))
  refine ⟨b.pc,(regs 4 (by decide) (by decide)).trans a.sp,
    (regs 5 (by decide) (by decide)).trans a.bp,b.si,?_,?_,?_,?_,?_⟩
  · have post : memLoad z.ram 0x4292e0 64 = 5 := by
      refine (f.load ?_).trans ?_
      · simp [Inside,Window] <;> intros <;> omega
      · direct_readback [workHeader]
    rw [b.mem]
    direct_readback [workPublish]
    exact post
  · rw [b.mem]
    direct_readback [workPublish]
  · intro j hj hi
    exact (regs j hj (by simp; omega)).trans (a.high j hj hi)
  · rw [b.mem]
    exact workNode_ready a.zero name f
  · rw [b.mem]
    refine (a.frame.mono ?_).trans (((workHeader_frame _).mono ?_).trans
      ((f.mono ?_).trans ((workPublish_frame _).mono ?_)))
    all_goals intro p hp; unfold Window at *; omega

theorem workInstall (h : WorkFilled x y) : GuardCert (10 + (5 * 4 + 8)) y (WorkDir x) := by
  refine (workWrite h.pc h.off h.base h.num).bind fun _ a => ?_
  have dest := (a.keep 12 (by decide) (by decide)).trans h.dest
  refine (workName a.pc a.ax dest).bind fun z path => ?_
  obtain ⟨pc,_,pass,name,f⟩ := path
  rw [a.mem] at f
  have keep : KeepsRegs [0,1] y.regs z.regs := (a.keep.mono (by simp)).trans pass
  have saved : memLoad z.ram 0x123ffa0 64 = 2 := by
    refine (f.load ?_).trans ?_
    · simp [Inside,Window] <;> intros <;> omega
    · direct_readback [workHeader]
      exact h.saved
  refine (workPublish_run pc ((keep 5 (by decide) (by decide)).trans h.bp)
    ((keep 3 (by decide) (by decide)).trans h.bx)
    ((keep 13 (by decide) (by decide)).trans h.off)
    ((keep 15 (by decide) (by decide)).trans h.found) saved).weaken ?_
  exact fun _ b => workFinish h keep name f b

theorem workDir {x : View} (pc : x.pc = 0x2039f5) (sp : x.regs[4] = 0x123ff90)
    (bp : x.regs[5] = 0x123ffd0) (si : x.regs[6] = 2) (num : memLoad x.ram 0x4292e0 64 = 4)
    (one : memLoad x.ram 0x224b48 64 = 2) (two : memLoad x.ram 0x226bb0 64 = 3)
    (vacant : memLoad x.ram 0x228c18 64 = 0) : GuardCert workCost x (WorkDir x) :=
  (workSearch pc sp bp si one two vacant).bind fun _ free =>
    (workFill num free).bind fun _ done => workInstall done

end Kernel.Proofs.Direct.Ramfs
