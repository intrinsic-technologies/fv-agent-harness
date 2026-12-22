import Kernel.Proofs.ConsoleRunAdminReport
import Kernel.Proofs.AssemblySliceOffline
import Kernel.Proofs.RunGuardHostArmed
import Kernel.Proofs.BootContinuationBeforeScrub
import Kernel.Proofs.AssemblySliceReported
import Kernel.Proofs.KeyWipeBridgeFirst

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open RunGuardCold (FirstStop HostArmed OfflineReturn AdminReport AdminReported)
open KeyHandoff

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e source : PlatformEnv} {sig : SignalSchedule}
  {b x y z c start : PlatformState} {up : Bool} {i j s l : Nat} {state : GrubBoot.State}

def AtAdminReport (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Resume.Post := fun i x =>
  ∃ up, AdminReport w e sig b i x up ∧ WipeCpu b.cpu x.cpu ∧
    Span e sig (StagePrefix e sig) 0 b i x

def AdminPath (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Prop :=
  ∀ {i x j y}, HostArmed w e sig b i x j y →
    Resume.Plan e sig (Tick w e sig b) j y (AtAdminReport w e sig b)

structure InstallCall (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (up : Bool) (j : Nat) (y : PlatformState)
    (s : Nat) (z : PlatformState) : Prop where
  hand : LoaderBoundary.AtHandoff w e sig b j y s z
  key : WipeSource w e sig b up s z
  scrub : Resume.PlanCost e sig (Tick w e sig b) 2618 s z (LoaderBoundary.ScrubInput w e sig b s z up)
  system : UserState.System z.cpu
  debug : UserInstr.BusLockOff z.cpu
  device : DmaRun.BootDevice e sig b up s z

def AtInstall (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Resume.Post := fun s z => ∃ up j y, InstallCall w e sig b up j y s z

theorem adminInstall (hb : Booted pin w e b) (out : AtAdminReport w e sig b i x) :
    Resume.Plan e sig (Tick w e sig b) i x (AtInstall w e sig b) := by
  obtain ⟨up,report,cpu,stage⟩ := out
  apply (report.run hb cpu stage).bind
  intro j y done
  obtain ⟨_,_,_,_,ret,_,_,exit⟩ := done.caller
  obtain ⟨seg,sys,dbg⟩ := done.cpu.boot hb
  have pos := exit.done.pos
  apply (exit.handoff hb (ret.start hb).bp done.strings done.before done.tables).weaken
  intro s z hand
  have key := WipeSource.fromHandoff hb done.stage exit done.mac done.hist seg hand
  have scrub := hand.install hb (stageFrame hb done.stage) exit.ready pos.atIndex pos.covered
    exit.done.status done.mac done.hist
  exact ⟨up,j,y,hand,key,scrub,hand.fields.1 sys,dbg.transfer hand.fields.2.debugctl,
    hand.device hb done.device⟩

theorem offlineInstall (hb : Booted pin w e b) (out : OfflineReturn w e sig b i x j y) :
    Resume.Plan e sig (Tick w e sig b) j y (AtInstall w e sig b) := by
  obtain ⟨_,_,_,_,_,_,_,exit⟩ := out.caller
  obtain ⟨mac,hist,_⟩ := reportMac hb out
  have cur := out.reset.post.2.2.2.2.1
  have init := DmaRun.unused_reset (DmaRun.scheduled_boot hb out.reset.early)
    (cur.beforeTx hb) out.device
  have dev := (DmaRun.BootDevice.offline init).report hb exit.done
  obtain ⟨_,sys,dbg⟩ := offlineCpu hb out
  have pos := exit.done.pos
  apply (offlineSource hb out).weaken
  rintro s z ⟨hand,key⟩
  have scrub := hand.install hb (stageFrame hb (offlineStage hb out)) exit.ready pos.atIndex
    pos.covered exit.done.status mac hist
  exact ⟨false,j,y,hand,key,scrub,hand.fields.1 sys,dbg.transfer hand.fields.2.debugctl,
    hand.device hb dev⟩

theorem toInstall (hb : Booted pin w e b) (admin : AdminPath w e sig b) :
    Resume.Plan e sig (Tick w e sig b) 0 b (AtInstall w e sig b) := by
  apply (BootPair.resetPlan hb sig).bind
  intro i x reset
  rcases reset.cases with ⟨_,_,start⟩ | ⟨_,_,_,_,_,_,_,_,_,_,report,_⟩
  · apply (reset.armedTick hb start).plan.bind
    exact fun armed => (admin armed).bind (adminInstall hb)
  exact (reset.offline hb report.pc).bind (offlineInstall hb)

theorem InstallCall.launch (call : InstallCall w e sig b up j y s z) :
    Resume.Plan e sig (Tick w e sig b) s z (Installed w e sig b up j y) := by
  obtain ⟨_,_,past,_,logs,_⟩ := call.key.atCall
  apply call.scrub.plan.bind
  intro i x input
  have ret := Registry.Wipe.fromScrubInput call.key.call.boot input call.key.segments past logs
    call.system call.debug call.device
  apply ret.history.plan.weaken
  rintro l c ⟨_,lo,visit⟩
  exact ⟨s,z,i,x,call.hand,call.key,input,lo,visit⟩

theorem Installed.pairedEntry (done : Installed w e sig b up j y l c) (hb : Booted pin w e b) :
    KeyHandoff.Entry w e sig b l := by
  have first := (done.chosen hb).2
  obtain ⟨_,_,_,_,_,key,_⟩ := done
  obtain ⟨_,_,_,ret,_⟩ := first.landing
  exact (key.entry ret.launch.first).2

theorem adminStartup (hb : Booted pin w e b) (admin : AdminPath w e sig b) :
    Resume.Plan e sig (Tick w e sig b) 0 b (Chosen FirstStop w e sig b) := by
  apply (toInstall hb admin).bind
  rintro s z ⟨_,_,_,call⟩
  exact call.launch.weaken fun out => out.chosen hb

theorem keyStartup (admin : ∀ {w e b}, Booted pin w e b → ∀ sig, AdminPath w e sig b) :
    KeyHandoff.Startup := by
  apply KeyHandoff.Startup.ofSource
  intro w e b hb sig
  apply (toInstall hb (admin hb sig)).toPrefix.weaken
  rintro _ _ ⟨up,_,_,call⟩
  exact ⟨up,call.key⟩

end Kernel.Proofs.Direct.Assembly.Slice
