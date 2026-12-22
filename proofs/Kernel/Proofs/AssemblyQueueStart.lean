import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.ServiceBootCoverage
import Kernel.Proofs.AssemblyQueueBoot
import Kernel.Proofs.AssemblyQueueVisit
import Kernel.Proofs.AssemblyBootReport
import Kernel.Proofs.EgressRunReport

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open RunGuardCold (FirstStop HostArmed OfflineReturn AdminReport AdminReported)
open KeyHandoff
open RunIngress (BootCoverage)
open Kernel.Proofs.Direct.EgressRun (BootCq TxWords)
open NetRun.DenialVisit (QueueCut)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {w : InitialWorld} {e source : PlatformEnv} {sig : SignalSchedule}
  {b x y z c start : PlatformState} {up : Bool} {i j s l : Nat} {state : GrubBoot.State}

def TxInitial (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (up : Bool) (i : Nat) (x : PlatformState) : Prop :=
  BootCoverage e sig b i ∧ (up = true → BootCq e sig b i x ∧ NicBar.TxSeat x)

omit [Kernel.Proofs.NetworkConfig] in
theorem reportDeviceQuiet (dev : DmaRun.BootDevice e sig b true i x) :
    RunService.QuietDevice x.nic.dev := by
  cases dev with
  | online a =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,groups,_⟩ := a.hardware
    exact ⟨⟨a.read,a.admin,a.tx.idle.1,a.tx.idle.2.1⟩,groups⟩

theorem reportCoverage (hb : Booted pin w e b)
    (dev : DmaRun.BootDevice e sig b up i x) (prior : BootCoverage e sig b i)
    (path : Span e sig (Console.Report.Check Kernel.Proofs.selectedDestination w e sig b) i x j y) :
    BootCoverage e sig b j :=
  prior.extend dev.before.state dev.before.cover
    (dev.cover hb path (fun s => DmaRun.check_dma s)
      (fun s => DmaRun.register_step s.barFrame (DmaRun.check_dma s).1))

theorem TxInitial.console (pre : TxInitial e sig b up i x) (hb : Booted pin w e b)
    (src : AdminReport w e sig b i x up) (done : AdminReported w e sig b i x up j y) :
    TxInitial e sig b up j y := by
  obtain ⟨_,_,_,_,_,_,_,exit⟩ := done.caller
  have path := exit.done.path
  refine ⟨reportCoverage hb src.device pre.1 path,?_⟩
  intro online
  subst up
  obtain ⟨cq,seat⟩ := pre.2 rfl
  have same := quietPersistentSpan (reportDeviceQuiet src.device) (cq.dma hb) path
    (fun step => EgressRun.report_empty step)
  refine ⟨cq.report hb path,seat.keep same (exit.done.frame.mono ?_)⟩
  intro p hp
  refine ⟨⟨(txWordConsoleByte hb.1 hp).1,?_⟩,?_⟩
  · change ¬ Direct.Window 0x123fd30 344 p
    unfold EgressRun.TxIndices Direct.Window at hp
    unfold Direct.Window
    omega
  · change ¬ (0xea600000 ≤ p.toNat ∧ p.toNat < 0xea601000)
    unfold EgressRun.TxIndices Direct.Window at hp
    omega

def AtTxReport (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Resume.Post := fun i x =>
  ∃ up, AdminReport w e sig b i x up ∧ WipeCpu b.cpu x.cpu ∧
    Span e sig (StagePrefix e sig) 0 b i x ∧ TxInitial e sig b up i x

def TxAdminPath (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Prop :=
  ∀ {i x j y}, HostArmed w e sig b i x j y →
    Resume.Plan e sig (Tick w e sig b) j y (AtTxReport w e sig b)

def AtTxInstall (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Resume.Post := fun s z =>
  ∃ up j y, InstallCall w e sig b up j y s z ∧ DmaRun.BootDevice e sig b up j y ∧ TxInitial e sig b up j y

theorem adminTxInstall (hb : Booted pin w e b) (out : AtTxReport w e sig b i x) :
    Resume.Plan e sig (Tick w e sig b) i x (AtTxInstall w e sig b) := by
  obtain ⟨up,report,cpu,stage,pre⟩ := out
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
  exact ⟨up,j,y,⟨hand,key,scrub,hand.fields.1 sys,dbg.transfer hand.fields.2.debugctl,
    hand.device hb done.device⟩,done.device,pre.console hb report done⟩

theorem offlineTxInstall (hb : Booted pin w e b) (out : OfflineReturn w e sig b i x j y) :
    Resume.Plan e sig (Tick w e sig b) j y (AtTxInstall w e sig b) := by
  obtain ⟨_,_,_,_,_,_,_,exit⟩ := out.caller
  obtain ⟨mac,hist,_⟩ := reportMac hb out
  have cur := out.reset.post.2.2.2.2.1
  have init := DmaRun.unused_reset (DmaRun.scheduled_boot hb out.reset.early)
    (cur.beforeTx hb) out.device
  have offline := DmaRun.BootDevice.offline init
  have dev := offline.report hb exit.done
  have prior := reportCoverage hb offline (out.reset.post.bootCoverage hb) exit.done.path
  obtain ⟨_,sys,dbg⟩ := offlineCpu hb out
  have pos := exit.done.pos
  apply (offlineSource hb out).weaken
  rintro s z ⟨hand,key⟩
  have scrub := hand.install hb (stageFrame hb (offlineStage hb out)) exit.ready pos.atIndex
    pos.covered exit.done.status mac hist
  exact ⟨false,j,y,⟨hand,key,scrub,hand.fields.1 sys,dbg.transfer hand.fields.2.debugctl,
    hand.device hb dev⟩,dev,prior,fun h => nomatch h⟩

theorem toTxInstall (hb : Booted pin w e b) (admin : TxAdminPath w e sig b) :
    Resume.Plan e sig (Tick w e sig b) 0 b (AtTxInstall w e sig b) := by
  apply (BootPair.resetPlan hb sig).bind
  intro i x reset
  rcases reset.cases with ⟨_,_,start⟩ | ⟨_,_,_,_,_,_,_,_,_,_,report,_⟩
  · apply (reset.armedTick hb start).plan.bind
    exact fun armed => (admin armed).bind (adminTxInstall hb)
  exact (reset.offline hb report.pc).bind (offlineTxInstall hb)

theorem firstQueueWithCoverage (hb : Booted pin w e b) (admin : TxAdminPath w e sig b)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) i) :
    BootCoverage e sig b i ∧ QueueCut e sig b i (traceWith e sig b i) := by
  have plan : Resume.Plan e sig (Tick w e sig b) 0 b
      (fun l c => ∃ up j y, Installed w e sig b up j y l c ∧ DmaRun.BootDevice e sig b up j y ∧ TxInitial e sig b up j y) := by
    apply (toTxInstall hb admin).bind
    rintro _ _ ⟨up,j,y,call,dev,pre⟩
    exact call.launch.weaken fun out => ⟨up,j,y,out,dev,pre⟩
  obtain ⟨l,c,path,_,up,j,y,out,dev,pre⟩ := KeyHandoff.before_user plan.toPrefix (b := b) rfl
    covered_zero (fun step => step.kernel) (Nat.zero_le _) first.1
  obtain rfl := (out.pairedEntry hb).first.unique first
  obtain rfl := (path.traced (b₀ := b) rfl covered_zero).2.1
  have launch := out.txSpan hb
  have prior := pre.1.extend dev.before.state dev.before.cover
    (dev.cover hb launch (fun step => step.1) (fun step => step.2))
  refine ⟨prior,QueueCut.first hb first prior ?_⟩
  intro online
  have live := out.upOfOnline online
  subst up
  obtain ⟨cq,seat⟩ := pre.2 rfl
  have same := quietPersistentSpan (reportDeviceQuiet dev) (cq.dma hb) launch
    (fun step => step.1.1)
  exact ⟨(out.transmit hb cq seat.words).1,firstHardware hb first online,
    seat.keep same (out.txWordFrame hb.1)⟩

theorem firstQueueOfAdmin (hb : Booted pin w e b) (admin : TxAdminPath w e sig b)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) i) :
    QueueCut e sig b i (traceWith e sig b i) :=
  (firstQueueWithCoverage hb admin first).2

theorem firstBootCoverage (hb : Booted pin w e b) (admin : TxAdminPath w e sig b)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) i) : BootCoverage e sig b i :=
  (firstQueueWithCoverage hb admin first).1

end Kernel.Proofs.Direct.Assembly.Slice
