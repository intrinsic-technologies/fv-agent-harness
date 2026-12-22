import Kernel.Proofs.RoleLoaderBudgetWipe

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RoleLoader.Budget
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open KeyHandoff NetRun RunGuardCold
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {up : Bool}
  {b x y : PlatformState} {i j k n : Nat} {r : Regs}

theorem reported (hb : Booted pin w e b)
    (exit : BootPair.Reported w e sig b r up k i x j y)
    (bp : r[5] = 0x123fff0) (strings : EntryRestore.Handoff.StringReady y)
    (before : Registry.PC.Before (traceWith e sig b) j) (tables : UserRun.TableFrame b y)
    (mac : NicAdmin.Mac.Continuing w e sig b j) (hist : MacLog.At w e sig b j)
    (dev : DmaRun.BootDevice e sig b up j y) (seg : UserInstr.Segments y.cpu)
    (sys : UserState.System y.cpu) (dbg : UserInstr.BusLockOff y.cpu)
    (path : Span e sig (StagePrefix e sig) 0 b j y)
    (budget : Frame BudgetBytes b.cpu.external x.cpu.external)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) n) :
    Uncharged e sig b n (traceWith e sig b n) ∧
    ∃ s z l d t c, LoaderBoundary.AtHandoff w e sig b j y s z ∧
      LoaderBoundary.ScrubInput w e sig b s z up l d ∧
      Span e sig (Assembly.Tick w e sig b) j y l d ∧
      Frame BudgetBytes b.cpu.external d.cpu.external ∧
      l + 6 ≤ t ∧ WipeReturned w e sig l d t c ∧ AtConsoleReturn w e sig b up t c ∧
      t + 243 ≤ n ∧ Registry.FirstLaunch w e sig b up t c n (traceWith e sig b n) ∧
      FirstStop w e sig b n (traceWith e sig b n) := by
  have steps := (path.traced (b₀ := b) rfl covered_zero).2.2
  have logs : Journals e sig b j := fun t lt => (steps t (Nat.zero_le _) lt).1.2.1
  have pos := exit.done.pos
  have le : j ≤ n := Nat.le_of_not_gt fun lt => pos.prior n lt first.1
  have plan := NetRun.Loader.scrub exit hb bp strings before tables (stageFrame hb path) mac hist
  obtain ⟨l,d,ticks,lo,⟨s,z,hand,input⟩,fr⟩ := before_user plan.toPrefix
    pos.atIndex pos.covered (fun step => step.kernel) le first.1
  obtain ⟨cov,state,_⟩ := ticks.traced pos.atIndex pos.covered
  have kept := budget.trans fr
  obtain ⟨t,c,elapsed,done,ret,lower,launch,stop,unspent⟩ :=
    wipe hb input (hand.segments seg) (hand.preUser pos.atIndex pos.prior)
      (hand.journals logs pos.atIndex) (hand.fields.1 sys) (dbg.transfer hand.fields.2.debugctl)
      (hand.device hb dev) kept state cov lo first
  exact ⟨unspent,s,z,l,d,t,c,hand,input,ticks,kept,elapsed,done,ret,lower,launch,stop⟩

theorem offline (hb : Booted pin w e b) (out : OfflineReturn w e sig b i x j y)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) n) : Uncharged e sig b n (traceWith e sig b n) := by
  obtain ⟨_,_,_,_,ret,_,_,exit⟩ := out.caller
  obtain ⟨mac,hist,_⟩ := reportMac hb out
  have cur := out.reset.post.2.2.2.2.1
  have init := DmaRun.unused_reset (DmaRun.scheduled_boot hb out.reset.early)
    (cur.beforeTx hb) out.device
  have dev := (DmaRun.BootDevice.offline init).report hb exit.done
  obtain ⟨seg,sys,dbg⟩ := Assembly.Slice.offlineCpu hb out
  exact (reported hb exit (ret.start hb).bp (out.strings.ready out.reset.post.strings)
    out.before out.tables mac hist dev seg sys dbg (offlineStage hb out)
    (resetFrame hb out.reset) first).1

theorem admin (hb : Booted pin w e b) (out : AdminReported w e sig b i x up j y)
    (budget : Frame BudgetBytes b.cpu.external x.cpu.external)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) n) : Uncharged e sig b n (traceWith e sig b n) := by
  obtain ⟨_,_,_,_,ret,_,_,exit⟩ := out.caller
  obtain ⟨seg,sys,dbg⟩ := out.cpu.boot hb
  exact (reported hb exit (ret.start hb).bp out.strings out.before out.tables
    out.mac out.hist out.device seg sys dbg out.stage budget first).1

theorem atReport (hb : Booted pin w e b) (h : Assembly.Slice.AtAdminReport w e sig b i x)
    (budget : Frame BudgetBytes b.cpu.external x.cpu.external)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) n) : Uncharged e sig b n (traceWith e sig b n) := by
  obtain ⟨_,entry,cpu,stage⟩ := h
  obtain ⟨_,_,_,_,_,_,_,pre,_⟩ := entry.caller
  have pos := pre.serial.pos
  have le : i ≤ n := Nat.le_of_not_gt fun lt => pos.prior n lt first.1
  obtain ⟨_,_,_,_,out⟩ := before_user (entry.run hb cpu stage).toPrefix
    pos.atIndex pos.covered (fun step => step.kernel) le first.1
  exact admin hb out budget first

end Kernel.Proofs.Direct.RoleLoader.Budget
