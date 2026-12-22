import Kernel.Proofs.ColdGuardPagingNicFiles
import Kernel.Proofs.NicExecQueueCommand
import Kernel.Proofs.RamfsThroughNicFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec.Queue
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry EntryRestore.Handoff
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

structure AtCaller (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (t : Nat) (regs : Regs) (h i : Nat) (x : PlatformState) : Prop where
  ready : NicBar.Ready w e x
  report : BootPair.BeforeReport w e sig b t i x
  files : BootPair.BootFiles w x.cpu.external
  ramfs : Ramfs.Ready w x.cpu.external
  before : PC.Before (traceWith e sig b) i
  strings : StringReady x
  tx : EgressRun.BeforeTx e sig b i x
  mac : EgressRun.Adopted w e sig b i
  rx : BeforePost e sig b i x
  zero : RunService.ClearCq x.cpu.external
  events : NicBar.EventState 0 false x
  admin : NicBar.AdminRegs x.nic.cfg x.cpu.external
  aenq : NicBar.AenqRegs x.nic.cfg x.cpu.external
  tail : memLoad x.cpu.external 0x62a9e0 16 = BitVec.ofNat 16 h
  off : memLoad x.cpu.external 0x62a9d8 32 = 0
  saved : Saved regs x.cpu.external
  counters : Counters x.cpu.external

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {i j t h : Nat} {r regs : Regs} {P : Check}

theorem moveCaller (h0 : AtCaller w e sig b t regs h i x) (hw : valid w)
    (ready : NicBar.Ready w e y) (report : BootPair.BeforeReport w e sig b t j y)
    (fixed : Frame (nicFixed w) x.cpu.external y.cpu.external)
    (path : Span e sig (PC.protect P) i x j y) (step : StringStep x y)
    (hist : NicBar.RxHistory w e sig b i x j y)
    (rx : BeforePost e sig b j y) (zero : RunService.ClearCq y.cpu.external)
    (ctrl : NicBar.ControlRun 0 false e sig i x j y)
    (fr : Frame BootPair.ResetWords.area x.cpu.external y.cpu.external) :
    AtCaller w e sig b t regs h j y := by
  have control : Inside BootPair.ResetWords.area 0x62a9d8 10 :=
    ⟨by decide,by decide,fun _ lo hi => .inr (.inl ⟨lo,hi⟩)⟩
  exact ⟨ready,report,h0.files.nic hw fixed,h0.ramfs.nic hw fixed,
    h0.before.through h0.tx.state h0.tx.cover path,step.ready h0.strings,hist.tx,hist.mac,
    rx,zero,ctrl.state,ctrl.admin h0.admin,ctrl.aenq h0.aenq,
    (fr.load (a := 0x62a9e0) (n := 16) (control.sub 8 2 (by decide))).trans h0.tail,
    (fr.load (a := 0x62a9d8) (n := 32) (control.sub 0 4 (by decide))).trans h0.off,
    h0.saved.frame (fr.mono fun _ => Or.inl),
    h0.counters.frame (fr.mono fun _ hp => .inr (.inr hp))⟩

theorem CallerSpan.advance (span : CallerSpan w e sig i x j y)
    (hb : Booted pin w e b) (start : AtCaller w e sig b t regs h i x)
    (ready : NicBar.Ready w e y) :
    AtCaller w e sig b t regs h j y ∧ NicBar.RxHistory w e sig b i x j y ∧
      NicBar.ControlRun 0 false e sig i x j y ∧ y.nic.dev.ctrl.credits = x.nic.dev.ctrl.credits := by
  have hist := span.history hb start.tx start.mac
  obtain ⟨rx,zero⟩ := span.ingress start.rx start.zero
  obtain ⟨ctrl,credits⟩ := span.control start.events
  exact ⟨moveCaller start hb.1 ready (span.report start.report ready) span.fixed span.path
    span.fields hist rx zero ctrl (span.controls hb.1),hist,ctrl,credits⟩

theorem RssCall.advance (out : RssCall w e sig b r i x j y)
    (hb : Booted pin w e b) (start : AtCaller w e sig b t regs 9 i x)
    (ctrl : NicBar.ControlRun 0 false e sig i x j y) :
    AtCaller w e sig b t regs 9 j y ∧ NicBar.RxHistory w e sig b i x j y ∧
      NicAdmin.Submit.Call w e 0x123fde8 0x123fe30 0x20a044 9 FlowCert.queueBytes y := by
  have hist := out.history hb start.tx start.mac
  have call := out.command hb.1 start.tail
  exact ⟨moveCaller start hb.1 call.ready (out.report start.report) out.fixed out.path out.fields
    hist out.before (start.zero.frame out.cq) ctrl (out.controls hb.1),hist,call⟩

end Kernel.Proofs.Direct.NicExec.Queue
