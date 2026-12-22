import Kernel.Proofs.ConsoleRunToStage
import Kernel.Proofs.ConsoleRunClearRegs
import Kernel.Proofs.EntryRestoreHandoffJournal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console.Payload
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable EntryRestore EntryRestore.Rep
open Kernel.Proofs.Registry
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b₀ z b a c : PlatformState} {s i j k : Nat} {up : Bool} {P : Check}

def installCost := stageCost+2048+9

structure Installed (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (b : PlatformState) (up : Bool) (j : Nat) (c : PlatformState) : Prop where
  ready : Live.Ready w e c
  clear : ¬ Resume.Pending c
  timing : Wipe.Timing sig i (Resume.Pending b) installCost j
  pc : c.cpu.RIP = 0x208c49
  regs : c.cpu.GPR = Borrow.wiped b.cpu.GPR
  pages : KeyPages w up c.cpu.external
  erased : ∀ p, Wipe.boot.area p → peek c.cpu.external p = some 0
  back : Wipe.page.backed c.cpu.external
  es : c.cpu.ES = b.cpu.ES
  frame : Frame (Retained w) b.cpu.external c.cpu.external
  root : c.cpu.CR3 = 0x1a00000
  pt : BootPT.Ready c.cpu.external
  flags : ∀ {model}, traceWith e sig model i = b → CoveredPrefix e sig model i →
    c.cpu.RFLAGS = (Borrow.wipeFlags
      (lastAF e sig (j-1) (traceWith e sig model (j-1)))).store (clearStatusFlags b.cpu.RFLAGS)

theorem installed (path : Span e sig P i b j a) (h : AfterStage w e sig i b up j a)
    (endRegs : Cleaned w e sig j a k c) : Installed w e sig i b up k c := by
  have hw := h.ready.cpu.world
  have fr := endRegs.frame
  have same : Borrow.wiped b.cpu.GPR = Borrow.wiped a.cpu.GPR :=
    Borrow.wiped_eq (h.keep.mono (by simp))
  refine ⟨endRegs.ready,endRegs.clear,h.timing.append endRegs.timing (by decide) h.clear,
    endRegs.pc,endRegs.regs.trans same.symm,h.pages.stable hw fr,
    fun p hp => (fr p (Wipe.stable hp hw)).trans (h.erased p hp),?_,?_,
    h.frame.trans (fr.mono fun _ hp => hp.2.2),(NicExec.cr3Through endRegs.quiet).trans h.root,
    h.pt.frame (fr.mono fun _ hp => Inputs.stable hw (Direct.Inputs.tables hp)),?_⟩
  · intro p hp
    rw [fr _ (Wipe.stable hp hw)]
    exact h.back p hp
  · exact endRegs.quiet.fold (fun _ x => x.cpu.ES = b.cpu.ES) h.es
      (fun _ _ _ _ prev _ step => (Handoff.quietES step).trans prev)
  · intro model start cov
    have atJ := path.traced start cov
    rw [endRegs.flags atJ.2.1 atJ.1,h.control]

namespace Installed
variable (h : Installed w e sig i b up j c)
include h

theorem keep : KeepsRegs [0,1,2,6,7,8,9,10,11] b.cpu.GPR c.cpu.GPR := by
  intro u hu clean
  rw [h.regs,Borrow.wiped_get,ite_eq_right clean]

theorem sp (head : Handoff.Entered w e sig s z i b) : c.cpu.GPR[4] = 0x123ffc8 :=
  (h.keep 4 (by decide) (by decide)).trans head.sp

theorem ret (head : Handoff.Entered w e sig s z i b) :
    memLoad c.cpu.external 0x123ffc8 64 = 0x20815d := by
  have area : Inside (Retained w) 0x123ffc8 8 := by
    refine ⟨Handoff.stackGuard.1,Handoff.stackGuard.2.1,?_⟩
    intro p lo hi
    have stable := Inputs.stable h.ready.cpu.world (Handoff.stackGuard.2.2 p lo hi)
    change 0x123ffc8 ≤ p.toNat at lo
    change p.toNat < 0x123ffc8 + 8 at hi
    refine ⟨?_,?_,stable⟩
    · rw [Wipe.boot_area]
      omega
    · change ¬ (0xbc3ef0000 ≤ p.toNat ∧ p.toNat < 0xbc3ef1000)
      omega
  exact (h.frame.load area).trans head.ret

theorem service (pre : ServiceInput b.cpu.external) : ServiceInput c.cpu.external := by
  refine pre.console h.ready.cpu.world (h.frame.mono ?_) h.back
  rintro p ⟨stable,page,boot,_⟩
  exact ⟨boot,page,stable⟩

end Installed
end Kernel.Proofs.Direct.Console.Payload
