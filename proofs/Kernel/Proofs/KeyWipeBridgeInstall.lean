import Kernel.Proofs.ConsoleRunToStage
import Kernel.Proofs.EntryRestoreHandoffState
import Kernel.Proofs.KeyWipeBridgeCopy

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.KeyHandoff
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.PageTable (privatePage)
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {w w' : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {online : Bool}
variable {a b b' c d x y z : PlatformState} {i j j' k m n : Nat} {o r : StepObs}

open EntryRestore EntryRestore.Rep RunIngress

def copyCost : Nat := 516 + Console.Payload.stageCost

omit [Kernel.Proofs.NetworkConfig] in
theorem copyCost_eq : copyCost = 561 := by decide

structure CopyReady (w : InitialWorld) (e : PlatformEnv) (b : PlatformState)
    (online : Bool) (a : PlatformState) : Prop where
  boot : Booted pin w e b
  ready : HighCert.Ready w e a
  mapped : Handoff.Mapped a
  pc : a.cpu.RIP = 0x208158
  sp : a.cpu.GPR[4] = 0x123ffd0
  di : a.cpu.GPR[7] = Wipe.page.linear
  nic : ∃ count, Console.Report.Fields w.deviceMac online count a.cpu.external

structure CopyDone (w : InitialWorld) (e : PlatformEnv) (a : PlatformState)
    (online : Bool) (c : PlatformState) : Prop where
  ready : Live.Ready w e c
  cur : Wipe.Cursor .boot 0 c
  sp : c.cpu.GPR[4] = 0x123ffc8
  ret : memLoad c.cpu.external 0x123ffc8 64 = 0x20815d
  keep : KeepsRegs [0,1,2,4,6,7,8,9,10,11] a.cpu.GPR c.cpu.GPR
  control : clearStatusFlags c.cpu.RFLAGS = clearStatusFlags a.cpu.RFLAGS
  frame : Frame (Handoff.Retained w) a.cpu.external c.cpu.external
  page : ramReadBytes c.cpu.external privatePage.base 4096 =
    startPage w.deviceMac online
  back : Wipe.page.backed c.cpu.external

theorem CopyDone.ofStage (head : Handoff.Entered w e sig i a k d)
    (stage : Console.Payload.BeforeStage w e sig k d online j c) : CopyDone w e a online c := by
  have area : Inside (Console.Payload.OutsidePage w) 0x123ffc8 8 := by
    refine ⟨Handoff.stackGuard.1,Handoff.stackGuard.2.1,?_⟩
    intro p lo hi
    refine ⟨?_,Inputs.stable stage.ready.cpu.world (Handoff.stackGuard.2.2 p lo hi)⟩
    change 0x123ffc8 ≤ p.toNat at lo
    change p.toNat < 0x123ffc8 + 8 at hi
    change ¬ (0xbc3ef0000 ≤ p.toNat ∧ p.toNat < 0xbc3ef1000)
    omega
  exact ⟨stage.ready,stage.cur,(stage.keep 4 (by decide) (by decide)).trans head.sp,
    (stage.frame.load area).trans head.ret,(head.keep.mono (by simp)).trans (stage.keep.mono (by simp)),
    stage.control.trans head.control,head.frame.trans (stage.frame.mono fun _ hp => ⟨hp.1,hp.2.2⟩),
    stage.page,stage.back⟩

theorem CopyDone.retBytes (out : CopyDone w e a online c) :
    BusMemory.ValueAt c.cpu.external 0x123ffc8 0x20815d#64 := by
  have bytes := BusMemory.of_present c.cpu.external 0x123ffc8 64
    (fun n hn => out.ready.cpu.present _ (Handoff.stackGuard.byte n hn))
  rw [out.ret] at bytes
  exact bytes

theorem CopyDone.console (out : CopyDone w e a online c) :
    Frame (Registry.consoleKeep w) a.cpu.external c.cpu.external := by
  refine out.frame.mono ?_
  rintro p ⟨stable,page,_,stack⟩
  refine ⟨page,?_,stable⟩
  unfold Window at stack ⊢
  omega

theorem CopyDone.flag (out : CopyDone w e a online c) :
    ramReadU32 c.cpu.external MacLog.flag = ramReadU32 a.cpu.external MacLog.flag := by
  apply Console.Report.flagFrame
  refine out.frame.mono fun p hp =>
    ⟨?_,?_,(Console.Report.fieldsStable out.ready.cpu.world p hp).1⟩
  · change ¬ (0xbc3ef0000 ≤ p.toNat ∧ p.toNat < 0xbc3ef1000)
    unfold Console.Report.NicFields Window at hp
    omega
  · unfold Console.Report.NicFields Window at hp
    unfold Window
    omega

structure CopyRun (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (a : PlatformState) (online : Bool) (j : Nat) (c : PlatformState) : Prop where
  path : Span e sig (Registry.PC.protect (CopyCheck w e sig)) i a j c
  timing : Wipe.Timing sig i (Resume.Pending a) copyCost j
  clear : ¬ Resume.Pending c
  done : CopyDone w e a online c

theorem CopyRun.run (h : CopyRun w e sig i a online j c) :
    HandoffRun e sig copyCost i a j c := .copy h.path h.timing (fun _ => h.clear)

theorem CopyReady.plan (h : CopyReady w e b online a) (sig : SignalSchedule) (i : Nat) :
    Resume.PlanCost e sig (Registry.PC.protect (CopyCheck w e sig)) copyCost i a
      (CopyRun w e sig i a online) := by
  have he := h.boot.2.1
  have entry := Handoff.enter (i := i) (sig := sig) he h.ready.toReady h.mapped h.pc h.sp h.di
  have first := entry.map (Q := Registry.PC.protect (CopyCheck w e sig))
    (fun _ _ _ _ _ step => ⟨.inl step.1,step.2⟩)
  apply first.history.bind (m := Console.Payload.stageCost)
  rintro k d ⟨path,_,head⟩
  obtain ⟨_,fields⟩ := h.nic
  have dma := Console.Payload.carry path (fun step => step.1.replays) h.ready.backed
  have copy := Console.Payload.toStage he head dma (fields.frame head.nicFields)
  have second := copy.map (Q := Registry.PC.protect (CopyCheck w e sig)) (fun _ _ _ _ _ step =>
    ⟨step.1.elim CopyCheck.guard (fun wr => .inr (.inl wr)),step.2⟩)
  apply second.history.weaken
  rintro j c ⟨rest,_,stage⟩
  exact ⟨path.trans rest,head.timing.append stage.timing (by decide) head.clear,stage.clear,
    .ofStage head stage⟩

end Kernel.Proofs.Direct.KeyHandoff
