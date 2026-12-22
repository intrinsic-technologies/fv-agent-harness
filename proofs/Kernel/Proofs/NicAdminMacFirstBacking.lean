import Kernel.Proofs.NicAdminMacEarlyReport
import Kernel.Proofs.RegistryPCWipeReported
import Kernel.Proofs.NicAdminMacSameSignals
import Kernel.Proofs.AssemblySliceOffline
import Kernel.Proofs.KeyWipeBridgeLoader
import Kernel.Proofs.KeyWipeBridgeReset
import Kernel.Proofs.PortCodecMacCommands
import Kernel.Proofs.HighCopyPool
import Kernel.Proofs.UserRunBacking
import Kernel.Proofs.KeyHandoffFirst
import Kernel.Proofs.BootContinuationBeforeScrub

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

structure EarlyChecks (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Prop where
  checks : ∀ {n}, MacLog.PreUser (traceWith e sig b) n → MacLog.Checks w e sig b n

theorem EarlyChecks.ofWipe (pos : Console.Position w e sig b i x)
    (past : Before w e sig b i) (hist : MacLog.At w e sig b i)
    (plan : Resume.PrefixPlan e sig (fun t u v o =>
      Tick w e sig b t u v o ∧ MacLog.Checks w e sig b t) i x
      (Wipe.ReportLaunch w e sig b up i x)) : EarlyChecks w e sig b := by
  constructor
  intro n pre
  rcases Nat.lt_or_ge n i with lt | lo
  · exact past n lt
  obtain ⟨m,_,hi,_,_,checked,_,endAt⟩ := Wipe.loggedThrough plan pos hist lo
  rcases Nat.eq_or_lt_of_le hi with rfl | lt
  · exact checked n lo (Nat.lt_succ_self _)
  obtain ⟨_,_,_,_,_,_,_,_,_,slot,_⟩ := endAt.resolve_left (Nat.ne_of_lt lt)
  exact (pre m (Nat.le_of_lt_succ lt) slot.1).elim

omit [Kernel.Proofs.NetworkConfig] in
theorem earlyStageLogs (stage : Span e sig (StagePrefix e sig) 0 b j y) :
    Journals e sig b j :=
  fun t lt => ((stage.traced (b₀ := b) rfl covered_zero).2.2 t (Nat.zero_le _) lt).1.2.1

theorem LoggedReport.earlyChecks (logged : LoggedReport w e sig b) (hb : Booted pin w e b)
    (stop : Resume.Ceases sig n) : EarlyChecks w e sig b := by
  obtain ⟨i,x,⟨online,report,cpu,stage⟩,past⟩ := logged
  obtain ⟨j,y,_,_,done⟩ := (report.run hb cpu stage).run stop
  obtain ⟨_,_,_,_,ret,_,_,exit⟩ := done.caller
  obtain ⟨seg,sys,dbg⟩ := done.cpu.boot hb
  obtain ⟨cov,atI,_⟩ := stage.traced (b₀ := b) rfl covered_zero
  have steps := (exit.entryMac atI cov report.mac report.hist).2.2
  have plan := Wipe.reportedLogged hb exit (ret.start hb).bp done.strings done.before done.tables
    (stageFrame hb done.stage) done.mac done.hist seg (earlyStageLogs done.stage) sys dbg done.device
  exact .ofWipe exit.done.pos (past.append steps) done.hist plan

theorem offlineEarlyChecks (hb : Booted pin w e b) (out : OfflineReturn w e sig b i x j y) :
    EarlyChecks w e sig b := by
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
    (stageFrame hb stage) mac hist seg (earlyStageLogs stage) sys dbg dev
  exact .ofWipe exit.done.pos (past.append steps) hist plan

theorem CommandJournal.earlyOnExtension (journals : CommandJournal)
    (hb : Booted pin w e b) (stop : Resume.Ceases sig n) : EarlyChecks w e sig b := by
  obtain ⟨i,x,_,_,reset⟩ := (BootPair.resetPlan hb sig).run stop
  rcases reset.cases with ⟨_,_,start⟩ | ⟨_,_,_,_,_,_,_,_,_,_,report,_⟩
  · obtain ⟨_,_,_,_,armed⟩ := (reset.armedTick hb start).plan.run stop
    exact (journals.armed hb stop armed).earlyChecks hb stop
  obtain ⟨_,_,_,_,out⟩ := (reset.offline hb report.pc).run stop
  exact offlineEarlyChecks hb out

theorem CommandJournal.earlyChecks (journals : CommandJournal) (hb : Booted pin w e b)
    (sig : SignalSchedule) : EarlyChecks w e sig b := by
  constructor
  intro n pre
  let alt : SignalSchedule := fun k => if k < n+1 then sig k else none
  have stop : Resume.Ceases alt (n+1) := by
    intro k lo
    simp only [alt,ite_eq_right (Nat.not_lt.mpr lo)]
    intro bad
    contradiction
  have eq : SameSignals sig alt (n+1) := fun _ lt => (ite_eq_left lt).symm
  have boot := journals.earlyOnExtension hb stop
  apply eq.checked (Nat.lt_succ_self n)
  apply boot.checks
  intro t hi
  rw [← eq.state (Nat.le_succ_of_le hi)]
  exact pre t hi

end Kernel.Proofs.Direct.NicAdmin.Mac

namespace Kernel.Proofs.Direct.BootLayout
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open RunGuardCold

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k : Nat}

theorem firstPresentEarly (hb : Booted pin w e b) (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) k)
    {i : Nat} : ∀ {j : Nat}, i ≤ j → j ≤ k → ∀ p,
      (peek (traceWith e sig b i).cpu.external p).isSome →
      (peek (traceWith e sig b j).cpu.external p).isSome := by
  intro j
  induction j with
  | zero =>
    intro le _
    obtain rfl := Nat.eq_zero_of_le_zero le
    exact fun _ h => h
  | succ j ih =>
    intro le hj p hp
    rcases Nat.lt_or_ge i (j+1) with lt | ge
    · have log := (NicAdmin.Mac.CommandJournal.earlyChecks PortCodec.commandJournal hb sig).checks
        (n := j) (fun t ht => first.2 t (by omega))
      exact SlotModel.HighCert.replayPresent log.success log.cpu p
        (ih (by omega) (by omega) p hp)
    · obtain rfl : i = j+1 := by omega
      exact hp

theorem firstWriteBackingEarly {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {k : Nat} (hb : Booted pin w e b) (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) k) :
    FlowCert.DmaBacked (traceWith e sig b k).cpu.external ∧
    HighCopy.PoolBacked (traceWith e sig b k).cpu.external ∧
    ∀ i, UserRun.SlotBacked (traceWith e sig b k).cpu.external i := by
  obtain ⟨i,x,_,lo,reset⟩ := KeyHandoff.before_user (b := b)
    (BootPair.resetPlan hb sig).toPrefix rfl covered_zero (fun step => step.kernel)
    (Nat.zero_le k) first.1
  have dma : FlowCert.DmaBacked (traceWith e sig b i).cpu.external := by
    rw [reset.state]
    exact reset.post.2.2.2.1
  refine ⟨fun p hp => firstPresentEarly hb first lo (Nat.le_refl _) p (dma p hp),
    fun p hp => firstPresentEarly hb first (Nat.zero_le k) (Nat.le_refl _) p
      (HighCopy.PoolBacked.boot hb p hp),
    fun j p hp => firstPresentEarly hb first (Nat.zero_le k) (Nat.le_refl _) p
      (UserRun.SlotBacked.boot hb j p hp)⟩

end Kernel.Proofs.Direct.BootLayout
