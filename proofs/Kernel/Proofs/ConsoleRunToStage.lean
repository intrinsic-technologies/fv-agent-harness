import Kernel.Proofs.ConsoleRunMacPlan
import Kernel.Proofs.ConsoleRunPageImage
import Kernel.Proofs.RegistryLaunch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console.Payload
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Elf EntryRestore EntryRestore.Rep
open Kernel.Spec.PageTable
open Kernel.Proofs.Registry
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {z b a c f : PlatformState} {s i j k l count : Nat} {up : Bool}

def stageCost := macCost+6*6+3

structure BeforeStage (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (b : PlatformState) (up : Bool) (j : Nat) (a : PlatformState) : Prop where
  ready : Live.Ready w e a
  cur : Wipe.Cursor .boot 0 a
  clear : ¬ Resume.Pending a
  timing : Wipe.Timing sig i (Resume.Pending b) stageCost j
  keep : KeepsRegs [0,1,2,6,7,8] b.cpu.GPR a.cpu.GPR
  page : ramReadBytes a.cpu.external privatePage.base 4096 = startPage w.deviceMac up
  back : Wipe.page.backed a.cpu.external
  control : clearStatusFlags a.cpu.RFLAGS = clearStatusFlags b.cpu.RFLAGS
  es : a.cpu.ES = b.cpu.ES
  frame : Frame (OutsidePage w) b.cpu.external a.cpu.external

theorem beforeStage (h : MacCopy w e sig i b up 6 j a)
    (step : Handoff.Timed w e sig 3 j a (Borrow.StageStart (view a)) k c) :
    BeforeStage w e sig i b up k c := by
  have fr := step.frame (fun _ q => q.ram)
  obtain ⟨y,out,mt,_⟩ := step.final
  have control : clearStatusFlags c.cpu.RFLAGS = clearStatusFlags a.cpu.RFLAGS :=
    (congrArg clearStatusFlags mt.flags).trans out.control
  have mapped := step.mapped h.mapped control (fr.mono fun _ hp => hp.2)
  have regs : c.cpu.GPR = y.regs := mt.regs
  have keep : KeepsRegs [0,1,7] a.cpu.GPR c.cpu.GPR := by rw [regs]; exact out.keep
  refine ⟨step.ready,?_,step.clear (by decide),
    h.timing.append step.timing (by decide) h.clear,
    (h.keep.mono (by simp)).trans (keep.mono (by simp)),
    (h.page.frame (c := c) h.ready.cpu.world fr).image,mapped.page,
    control.trans h.control,step.es.trans h.es,h.frame.trans (fr.mono fun _ hp => hp.2)⟩
  exact mapped.cursor .boot (mt.pc.trans out.pc) (by rw [regs]; exact out.di)
    (by rw [regs]; exact out.ax) (by rw [regs]; exact out.cx)

theorem toStage (he : EnvValid c6iMetalLayout e) (head : Handoff.Entered w e sig s z i b)
    (dma : FlowCert.DmaBacked b.cpu.external)
    (fields : Report.Fields w.deviceMac up count b.cpu.external) :
    Resume.PlanCost e sig (PC.protect (CopyCheck w e sig)) stageCost i b
      (BeforeStage w e sig i b up) := by
  have path := MacCopy.plan he head dma fields (Nat.le_refl 6)
  apply path.bind (m := 3)
  intro j a h
  have ip := h.pc.trans (ite_eq_left rfl)
  have cert := PC.Checked.Borrow.stage_start (x := view a) ip
  have step := Handoff.followPC (sig := sig) (i := j) he h.ready.toReady cert
  exact (fromRead step).weaken fun post => beforeStage h post

def Retained (w : InitialWorld) (p : Addr) := ¬ Wipe.boot.area p ∧ OutsidePage w p

structure AfterStage (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (b : PlatformState) (up : Bool) (j : Nat) (a : PlatformState) : Prop where
  ready : Live.Ready w e a
  clear : ¬ Resume.Pending a
  timing : Wipe.Timing sig i (Resume.Pending b) (stageCost+2048) j
  pc : a.cpu.RIP = 0x208c33
  keep : KeepsRegs [0,1,2,6,7,8] b.cpu.GPR a.cpu.GPR
  pages : KeyPages w up a.cpu.external
  erased : ∀ p, Wipe.boot.area p → peek a.cpu.external p = some 0
  back : Wipe.page.backed a.cpu.external
  control : clearStatusFlags a.cpu.RFLAGS = clearStatusFlags b.cpu.RFLAGS
  es : a.cpu.ES = b.cpu.ES
  frame : Frame (Retained w) b.cpu.external a.cpu.external
  root : a.cpu.CR3 = 0x1a00000
  pt : BootPT.Ready a.cpu.external

theorem afterStage (h : BeforeStage w e sig i b up j a)
    (post : Wipe.Post w e sig .boot j a k c) : AfterStage w e sig i b up k c := by
  obtain ⟨exit,time⟩ := post
  refine ⟨exit.ready,exit.clear,h.timing.append time (by decide) h.clear,exit.ip,?_,
    KeyPages.wipe exit h.page,fun _ hp => exit.zeroAt hp,exit.otherBacked (by intro eq; cases eq) h.back,
    (congrArg clearStatusFlags exit.flags).trans h.control,
    exit.es.trans h.es,(h.frame.mono (fun _ hp => hp.2)).trans
      (exit.keep.mono fun _ hp => ⟨hp.1,hp.2.2⟩),exit.root,exit.pt⟩
  apply h.keep.trans
  intro u hu ok
  have one : u ≠ 1 := fun eq => ok (by rw [eq]; decide)
  have seven : u ≠ 7 := fun eq => ok (by rw [eq]; decide)
  rw [exit.regs]
  simp [Wipe.update,Ne.symm one,Ne.symm seven]

theorem BeforeStage.wipe (h : BeforeStage w e sig i b up j a) (he : EnvValid c6iMetalLayout e) :
    Resume.PlanCost e sig (PC.protect (Wipe.Checked w e sig .boot)) 2048 j a
      (AfterStage w e sig i b up) := by
  have run := Wipe.plan (k := j) (sig := sig) he h.ready h.cur
  exact (run.map (Q := PC.protect (Wipe.Checked w e sig .boot))
    (fun _ _ _ _ _ g => ⟨g,g.skip⟩)).weaken fun post => afterStage h post

end Kernel.Proofs.Direct.Console.Payload
