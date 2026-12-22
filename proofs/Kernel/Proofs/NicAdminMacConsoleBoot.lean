import Kernel.Proofs.NicAdminMacSelected
import Kernel.Proofs.NicAdminMacEarlyReport
import Kernel.Proofs.RegistryPCWipeReported

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Mac
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.PageTable
open Assembly (Tick)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {i j n : Nat} {up : Bool}

open RunGuardCold BootPair Registry
open scoped X86.Machine.Hardware

open KeyHandoff (StagePrefix reportMac stageFrame offlineStage Journals)

theorem BootEvidence.ofWipe (pos : Console.Position w e sig b i x)
    (past : Before w e sig b i) (hist : MacLog.At w e sig b i)
    (plan : Resume.PrefixPlan e sig (fun t u v o =>
      Tick w e sig b t u v o ∧ MacLog.Checks w e sig b t) i x
      (Wipe.ReportLaunch w e sig b up i x)) : BootEvidence w e sig b := by
  constructor
  · intro n pre
    rcases Nat.lt_or_ge n i with lt | lo
    · exact past n lt
    obtain ⟨m,_,hi,_,_,checked,_,endAt⟩ := Wipe.loggedThrough plan pos hist lo
    rcases Nat.eq_or_lt_of_le hi with rfl | lt
    · exact checked n lo (Nat.lt_succ_self _)
    obtain ⟨_,_,_,_,_,_,_,_,_,slot,_⟩ := endAt.resolve_left (Nat.ne_of_lt lt)
    exact (pre m (Nat.le_of_lt_succ lt) slot.1).elim
  · intro j first
    exact (Wipe.loggedAt plan pos hist first).1.1

omit [Kernel.Proofs.NetworkConfig] in
theorem stageLogs (stage : Span e sig (StagePrefix e sig) 0 b j y) :
    Journals e sig b j :=
  fun t lt => ((stage.traced (b₀ := b) rfl covered_zero).2.2 t (Nat.zero_le _) lt).1.2.1

theorem LoggedReport.boot (logged : LoggedReport w e sig b) (hb : Booted pin w e b)
    (stop : Resume.Ceases sig n) : BootEvidence w e sig b := by
  obtain ⟨i,x,⟨online,report,cpu,stage⟩,past⟩ := logged
  obtain ⟨j,y,_,_,done⟩ := (report.run hb cpu stage).run stop
  obtain ⟨_,_,_,_,ret,_,_,exit⟩ := done.caller
  obtain ⟨seg,sys,dbg⟩ := done.cpu.boot hb
  obtain ⟨cov,atI,_⟩ := stage.traced (b₀ := b) rfl covered_zero
  have steps := (exit.entryMac atI cov report.mac report.hist).2.2
  have plan := Wipe.reportedLogged hb exit (ret.start hb).bp done.strings done.before done.tables
    (stageFrame hb done.stage) done.mac done.hist seg (stageLogs done.stage) sys dbg done.device
  exact .ofWipe exit.done.pos (past.append steps) done.hist plan

theorem offlineBoot (hb : Booted pin w e b) (out : OfflineReturn w e sig b i x j y) :
    BootEvidence w e sig b := by
  obtain ⟨_,_,_,_,ret,_,_,exit⟩ := out.caller
  obtain ⟨mac,hist,steps⟩ := reportMac hb out
  have cur := out.reset.post.2.2.2.2.1
  have past : Before w e sig b i := cur.fresh.checked
  have init := DmaRun.unused_reset (DmaRun.scheduled_boot hb out.reset.early)
    (cur.beforeTx hb) out.device
  have dev := (DmaRun.BootDevice.offline init).report hb exit.done
  obtain ⟨seg,sys,dbg⟩ := Assembly.Slice.offlineCpu hb out
  have stage := offlineStage hb out
  have plan := Wipe.reportedLogged hb exit (ret.start hb).bp
    (out.strings.ready out.reset.post.2.2.2.2.2.2.1) out.before out.tables
    (stageFrame hb stage) mac hist seg (stageLogs stage) sys dbg dev
  exact .ofWipe exit.done.pos (past.append steps) hist plan

theorem CommandJournal.onExtension (journals : CommandJournal)
    (hb : Booted pin w e b) (stop : Resume.Ceases sig n) : BootEvidence w e sig b := by
  obtain ⟨i,x,_,_,reset⟩ := (BootPair.resetPlan hb sig).run stop
  rcases reset.cases with ⟨_,_,start⟩ | ⟨_,_,_,_,_,_,_,_,_,_,report,_⟩
  · obtain ⟨_,_,_,_,armed⟩ := (reset.armedTick hb start).plan.run stop
    exact (journals.armed hb stop armed).boot hb stop
  obtain ⟨_,_,_,_,out⟩ := (reset.offline hb report.pc).run stop
  exact offlineBoot hb out

end Kernel.Proofs.Direct.NicAdmin.Mac
