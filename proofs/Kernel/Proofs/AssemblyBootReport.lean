import Kernel.Proofs.AssemblyBootFilter
import Kernel.Proofs.AssemblyVisitStart

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open RunGuardCold (FirstStop HostArmed OfflineReturn AdminReport AdminReported)
open KeyHandoff
open SlotModel.EgressRun.Filter (Template)
open NetRun.DenialVisit (VisitInvariant PhysicalStart OnlineBoot)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {w : InitialWorld} {e source : PlatformEnv} {sig : SignalSchedule}
  {b x y z c start : PlatformState} {up : Bool} {i j s l : Nat} {state : GrubBoot.State}

def OnlineAt (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (up : Bool) (i : Nat) (x : PlatformState) : Prop :=
  up = true → RunService.PostedRing e sig b i x ∧ Template x.cpu.external

theorem OnlineAt.report (pre : OnlineAt e sig b up i x) (hw : valid w)
    (done : AdminReported w e sig b i x up j y) : OnlineAt e sig b up j y := by
  intro yes
  obtain ⟨ring,template⟩ := pre yes
  obtain ⟨_,_,_,_,_,_,_,exit⟩ := done.caller
  refine ⟨ring.through (exit.done.path.map ?_),template.frame (exit.done.frame.mono ?_)⟩
  · intro k u v o edge chk
    have dma := DmaRun.check_dma chk
    exact ⟨edge,.inl (dma.2.preserves dma.1 (DmaRun.register_step chk.barFrame dma.1))⟩
  intro p hp
  refine ⟨⟨(filterConsoleByte hw hp).1,?_⟩,?_⟩
  · change ¬ Direct.Window 0x123fd30 344 p
    unfold Direct.Window at *
    omega
  · change ¬ (0xea600000 ≤ p.toNat ∧ p.toNat < 0xea601000)
    unfold Direct.Window at hp
    omega

def AtVisitReport (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Resume.Post := fun i x =>
  ∃ up, AdminReport w e sig b i x up ∧ WipeCpu b.cpu x.cpu ∧
    Span e sig (StagePrefix e sig) 0 b i x ∧ OnlineAt e sig b up i x

def VisitAdminPath (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Prop :=
  ∀ {i x j y}, HostArmed w e sig b i x j y →
    Resume.Plan e sig (Tick w e sig b) j y (AtVisitReport w e sig b)

def AtVisitInstall (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Resume.Post := fun s z =>
  ∃ up j y, InstallCall w e sig b up j y s z ∧ OnlineAt e sig b up j y

theorem adminVisitInstall (hb : Booted pin w e b) (out : AtVisitReport w e sig b i x) :
    Resume.Plan e sig (Tick w e sig b) i x (AtVisitInstall w e sig b) := by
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
    hand.device hb done.device⟩,pre.report hb.1 done⟩

theorem offlineVisitInstall (hb : Booted pin w e b) (out : OfflineReturn w e sig b i x j y) :
    Resume.Plan e sig (Tick w e sig b) j y (AtVisitInstall w e sig b) := by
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
  exact ⟨false,j,y,⟨hand,key,scrub,hand.fields.1 sys,dbg.transfer hand.fields.2.debugctl,
    hand.device hb dev⟩,fun h => nomatch h⟩

theorem toVisitInstall (hb : Booted pin w e b) (admin : VisitAdminPath w e sig b) :
    Resume.Plan e sig (Tick w e sig b) 0 b (AtVisitInstall w e sig b) := by
  apply (BootPair.resetPlan hb sig).bind
  intro i x reset
  rcases reset.cases with ⟨_,_,start⟩ | ⟨_,_,_,_,_,_,_,_,_,_,report,_⟩
  · apply (reset.armedTick hb start).plan.bind
    exact fun armed => (admin armed).bind (adminVisitInstall hb)
  exact (reset.offline hb report.pc).bind (offlineVisitInstall hb)

theorem Installed.upOfOnline (done : Installed w e sig b up j y l c)
    (online : ¬ Tx.nicOffline KernelLinkMap.pinned (traceWith e sig b l)) : up = true := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,launch,_⟩ := done
  obtain ⟨_,_,_,_,_,_,_,entry⟩ := launch.via
  cases up with
  | true => rfl
  | false => exact False.elim (online entry.result.status.1)

theorem onlineBootOfVisitPath
    (plans : ∀ {w e sig b}, Booted pin w e b → VisitAdminPath w e sig b) : OnlineBoot := by
  intro w e sig b i hb first online
  have plan : Resume.Plan e sig (Tick w e sig b) 0 b
      (fun l c => ∃ up j y, Installed w e sig b up j y l c ∧ OnlineAt e sig b up j y) := by
    apply (toVisitInstall hb (plans hb)).bind
    rintro _ _ ⟨up,j,y,call,pre⟩
    exact call.launch.weaken fun out => ⟨up,j,y,out,pre⟩
  obtain ⟨l,c,path,_,up,j,y,out,pre⟩ := KeyHandoff.before_user plan.toPrefix (b := b) rfl
    covered_zero (fun step => step.kernel) (Nat.zero_le _) first.1
  obtain rfl := (out.pairedEntry hb).first.unique first
  obtain rfl := (path.traced (b₀ := b) rfl covered_zero).2.1
  obtain ⟨ring,template⟩ := pre (out.upOfOnline online)
  exact ⟨ring.through ((out.ringSpan hb).map fun _ _ _ _ edge keep => ⟨edge,.inl keep⟩),
    out.filterTemplate hb.1 template⟩

theorem startOfVisitPath
    (plans : ∀ {w e sig b}, Booted pin w e b → VisitAdminPath w e sig b) : PhysicalStart VisitInvariant :=
  VisitInvariant.start (onlineBootOfVisitPath plans)

end Kernel.Proofs.Direct.Assembly.Slice
