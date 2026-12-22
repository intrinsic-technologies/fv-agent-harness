import Kernel.Proofs.RoleLoaderCwdPlan
import Kernel.Proofs.AssemblySlicePeerBase

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RoleLoader.Cwd
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice KeyHandoff
open RunGuardCold (OfflineReturn adminPath)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z c : PlatformState} {up : Bool} {i j s l n : Nat}

omit [Kernel.Proofs.NetworkConfig] in
theorem Own.startup {k : Fin 16} {p : Addr} (hp : Own k p) (small : k.val < 3) :
    SlotModel.Schedule.StartupBytes p := by
  unfold Own Window at hp
  refine ⟨SlotModel.Workspace.input (.inl (by omega)),?_,?_,?_⟩
  all_goals intro hit; unfold Window at hit; omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Own.launch {k : Fin 16} {p : Addr} (hp : Own k p) (small : k.val < 3) :
    Registry.launchBytes p := by
  unfold Own Window at hp
  refine ⟨SlotModel.Workspace.input (.inl (by omega)),?_⟩
  change (¬ Window 0x123ff50 176 p) ∧ ¬ Window 0x20d4dc 4 p
  unfold Window
  omega

theorem adminInstall (hb : Booted pin w e b) (out : AtAdminReport w e sig b i x) :
    Resume.Plan e sig (Assembly.Tick w e sig b) i x
      (fun s z => AtInstall w e sig b s z ∧ Small z.cpu.external) := by
  obtain ⟨up,report,cpu,stage⟩ := out
  apply (report.run hb cpu stage).bind
  intro j y done
  obtain ⟨_,_,_,_,ret,_,_,exit⟩ := done.caller
  obtain ⟨seg,sys,dbg⟩ := done.cpu.boot hb
  have pos := exit.done.pos
  apply (Cwd.handoff exit hb (ret.start hb).bp done.strings done.before done.tables).weaken
  rintro s z ⟨hand,small⟩
  have key := WipeSource.fromHandoff hb done.stage exit done.mac done.hist seg hand
  have scrub := hand.install hb (stageFrame hb done.stage) exit.ready pos.atIndex pos.covered
    exit.done.status done.mac done.hist
  exact ⟨⟨up,j,y,hand,key,scrub,hand.fields.1 sys,dbg.transfer hand.fields.2.debugctl,
    hand.device hb done.device⟩,small⟩

theorem offlineInstall (hb : Booted pin w e b) (out : OfflineReturn w e sig b i x j y) :
    Resume.Plan e sig (Assembly.Tick w e sig b) j y
      (fun s z => AtInstall w e sig b s z ∧ Small z.cpu.external) := by
  obtain ⟨_,_,_,_,ret,_,_,exit⟩ := out.caller
  obtain ⟨mac,hist,_⟩ := reportMac hb out
  have cur := out.reset.post.2.2.2.2.1
  have init := DmaRun.unused_reset (DmaRun.scheduled_boot hb out.reset.early)
    (cur.beforeTx hb) out.device
  have dev := (DmaRun.BootDevice.offline init).report hb exit.done
  obtain ⟨seg,sys,dbg⟩ := offlineCpu hb out
  have pos := exit.done.pos
  apply (Cwd.handoff exit hb (ret.start hb).bp (out.strings.ready out.reset.post.strings)
    out.before out.tables).weaken
  rintro s z ⟨hand,small⟩
  have key := WipeSource.fromHandoff hb (offlineStage hb out) exit mac hist seg hand
  have scrub := hand.install hb (stageFrame hb (offlineStage hb out)) exit.ready pos.atIndex
    pos.covered exit.done.status mac hist
  exact ⟨⟨false,j,y,hand,key,scrub,hand.fields.1 sys,dbg.transfer hand.fields.2.debugctl,
    hand.device hb dev⟩,small⟩

theorem toInstall (hb : Booted pin w e b) (admin : AdminPath w e sig b) :
    Resume.Plan e sig (Assembly.Tick w e sig b) 0 b
      (fun s z => AtInstall w e sig b s z ∧ Small z.cpu.external) := by
  apply (BootPair.resetPlan hb sig).bind
  intro i x reset
  rcases reset.cases with ⟨_,_,start⟩ | ⟨_,_,_,_,_,_,_,_,_,_,report,_⟩
  · apply (reset.armedTick hb start).plan.bind
    exact fun armed => (admin armed).bind (adminInstall hb)
  exact (reset.offline hb report.pc).bind (offlineInstall hb)

theorem launch (call : InstallCall w e sig b up j y s z) :
    Resume.Plan e sig (Assembly.Tick w e sig b) s z (fun l c =>
      Installed w e sig b up j y l c ∧
      ∃ i d, BootPair.FirstVisit (Registry.Wipe.Launched w e sig b up z i d) l c) := by
  obtain ⟨_,_,past,_,logs,_⟩ := call.key.atCall
  apply call.scrub.plan.bind
  intro i x input
  have ret := Registry.Wipe.fromScrubInput call.key.call.boot input call.key.segments past logs
    call.system call.debug call.device
  apply ret.history.plan.weaken
  rintro l c ⟨_,lo,visit⟩
  exact ⟨⟨s,z,i,x,call.hand,call.key,input,lo,visit⟩,i,x,visit⟩

theorem atFirst {d : PlatformState} (hb : Booted pin w e b) (small : Small z.cpu.external)
    (visit : BootPair.FirstVisit (Registry.Wipe.Launched w e sig b up z i d) l c) :
    Small c.cpu.external := by
  obtain ⟨_,_,_,_,_,_,_,launch,keep,_⟩ := visit
  obtain ⟨_,_,_,_,_,_,first,trace⟩ := launch.via
  refine ((small.frame keep ?_).frame first.frame ?_).frame trace.frame ?_
  · intro k lt p hp
    exact InitialBytes.console hb.1 (Own.initial hp lt)
  · intro k lt p hp
    exact Own.startup hp lt
  · intro k lt p hp
    exact Own.launch hp lt

theorem firstSmall (hb : Booted pin w e b) (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) n) :
    Small (traceWith e sig b n).cpu.external := by
  have plan : Resume.Plan e sig (Assembly.Tick w e sig b) 0 b (fun l c =>
      (∃ up j y, Installed w e sig b up j y l c) ∧ Small c.cpu.external) := by
    apply (toInstall hb (adminPath hb sig)).bind
    rintro _ _ ⟨⟨up,j,y,call⟩,small⟩
    exact (launch call).weaken fun out => ⟨⟨up,j,y,out.1⟩,
      by obtain ⟨_,_,visit⟩ := out.2; exact atFirst hb small visit⟩
  obtain ⟨l,c,path,_,⟨up,j,y,out⟩,small⟩ := KeyHandoff.before_user plan.toPrefix (b := b) rfl
    covered_zero (fun step => step.kernel) (Nat.zero_le _) first.1
  have key := out.pairedEntry hb
  obtain rfl := key.first.unique first
  obtain rfl := (path.traced (b₀ := b) rfl covered_zero).2.1
  exact small

end Cwd

open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Statement
open Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions

theorem firstCwd {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {n : Nat}
    (hb : Booted pin w e b) (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) n)
    (i : Fin 16) (small : i.val < 3) :
    (X86Proofs.memLoad (traceWith e sig b n).cpu.external
      (Kernel.Proofs.Direct.ProcessRun.fieldAddr i 724) 32).toNat < 256 :=
  Cwd.firstSmall hb first i small

end Kernel.Proofs.Direct.RoleLoader
