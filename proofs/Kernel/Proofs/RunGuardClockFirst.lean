import Kernel.Proofs.RunGuardClockRoles
import Kernel.Proofs.LoaderBoundaryColdRun
import Kernel.Proofs.KeyHandoffFirst
import Kernel.Proofs.RunGuardAdminPath
import Kernel.Proofs.RegistryPCFirstHorizon
import Kernel.Proofs.NanoTimeReply
import Kernel.Proofs.ClockCall.Boot

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open LoaderBoundary (Arrival AtHandoff ColdEvidence)
open ColdGuard (SessionByte Session)
open RunGuardCold KeyHandoff
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {i j k d : Nat} {r : Regs} {up : Bool}

namespace Calibration

theorem physical (arrived : Arrival w e y (Image w b (view y)) z) :
    Frame SessionByte y.cpu.external z.cpu.external := by
  obtain ⟨⟨linked,_,_,⟨_,kept⟩,_,fr⟩,_⟩ := arrived
  exact kept.trans (fr.mono fun _ hp => Inputs.stable linked.cpu.world (SessionByte.inputs hp))

theorem imagePlan (hb : Booted pin w e b) (exit : BootPair.Reported w e sig b r up k i x j y)
    (bp : r[5] = 0x123fff0) (strings : EntryRestore.Handoff.StringReady y) :
    Resume.Plan e sig (ColdEvidence.controlled w e sig) j y
      (fun _ c => Arrival w e y (Image w b (view y)) c) := by
  have first := LoaderBoundary.launchValidateCold (sig := sig) (i := j)
    hb exit.kept.roles.loader exit.ready exit.done.restored.pc exit.done.restored.sp
    exit.saved bp exit.kept.roles.memory exit.kept.fs strings
  refine ColdEvidence.append first.plan ?_
  rintro _ _ _ linked ready ⟨_,entered,validation,data⟩ mt fr
  exact throughRoles hb.2.1 linked ready entered exit.kept.dir ⟨validation,data⟩ mt fr

theorem handoff (hb : Booted pin w e b) (exit : BootPair.Reported w e sig b r up k i x j y)
    (bp : r[5] = 0x123fff0) (strings : EntryRestore.Handoff.StringReady y)
    (before : Registry.PC.Before (traceWith e sig b) j) (prior : UserRun.TableFrame b y) :
    Resume.Plan e sig (Assembly.Tick w e sig b) j y (fun t c =>
      AtHandoff w e sig b j y t c ∧ Session e sig b k c.cpu.external) := by
  apply (ColdEvidence.handoff hb.1 (imagePlan hb exit bp strings)
    exit.kept.roles.domain exit.kept.staging (fun _ h => h.1.console.handoff)
    exit.done.pos.atIndex exit.done.pos.covered before prior).weaken
  rintro t c ⟨arr,call,rest,span,covered,atT,pc,tables⟩
  exact ⟨⟨arr.weaken (fun _ h => h.1),call,rest,span,covered,atT,pc,tables⟩,
    exit.kept.session.frame (physical arr)⟩

theorem firstFrame (hw : valid w) (keep : Frame (Registry.consoleKeep w) x.cpu.external y.cpu.external)
    (ret : Registry.FirstLaunch w e sig b up i y j z) :
    Frame SessionByte x.cpu.external z.cpu.external := by
  obtain ⟨_,_,_,_,_,_,start,entry⟩ := ret.via
  refine Frame.trans (keep.mono ?_) (Frame.trans (start.frame.mono ?_) (entry.frame.mono ?_))
  · intro p hp
    refine ⟨Inputs.stable hw (SessionByte.inputs hp),?_,?_,?_⟩
    · change ¬ (0xbc3ef0000 ≤ p.toNat ∧ p.toNat < 0xbc3ef1000)
      unfold SessionByte Window at hp
      omega
    all_goals unfold SessionByte Window at hp; unfold Window; omega
  · intro p hp
    refine ⟨SessionByte.inputs hp,?_,?_,?_⟩
    all_goals unfold SessionByte Window at hp
    · unfold SlotModel.Schedule.offStack Window; omega
    · unfold Window; omega
    · unfold Window; omega
  · intro p hp
    refine ⟨SessionByte.inputs hp,?_⟩
    change (¬ Window 0x123ff50 176 p) ∧ ¬ Window 0x20d4dc 4 p
    unfold SessionByte Window at hp
    unfold Window
    omega

def AtFirst (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) : Resume.Post :=
  fun l c => Kernel.Proofs.Checked.FirstUser (traceWith e sig b) l ∧
    ∃ t, (62 ≤ t ∧ BootReading e sig b t) ∧ t ≤ l ∧ Session e sig b t c.cpu.external

theorem fromReport (hb : Booted pin w e b) (out : AdminReported w e sig b i x up j y) :
    Resume.Plan e sig (Assembly.Tick w e sig b) j y (AtFirst e sig b) := by
  obtain ⟨_,l,_,t,ret,lo,hi,exit⟩ := out.caller
  have steps := (out.stage.traced (b₀ := b) rfl covered_zero).2.2
  have logs : Journals e sig b j := fun u lt => (steps u (Nat.zero_le _) lt).1.2.1
  obtain ⟨seg,sys,dbg⟩ := out.cpu.boot hb
  have pos := exit.done.pos
  apply (handoff hb exit (ret.start hb).bp out.strings out.before out.tables).bind
  rintro s c ⟨hand,session⟩
  apply (hand.install hb (stageFrame hb out.stage) exit.ready pos.atIndex pos.covered
    exit.done.status out.mac out.hist).plan.bind
  intro u a input
  apply (Registry.Wipe.fromHandoff hb pos.atIndex hand input seg pos.prior logs sys dbg
    out.device).plan.weaken
  rintro n z ⟨_,_,_,_,_,_,_,launch,keep,_⟩
  have first := launch.entry.1
  have prior := ((ret.start hb).serial hb ret.afterAt.base).pos.prior
  have le : l ≤ n := Nat.le_of_not_gt fun lt => prior n lt first.1
  have reading := bootReading hb ret.afterAt.base.actual (show t < l by omega) session.sample
  exact ⟨first,t,⟨lo,reading⟩,by omega,session.frame (firstFrame hb.1 keep launch)⟩

theorem boot (hb : Booted pin w e b) (sig : SignalSchedule) :
    Resume.Plan e sig (Assembly.Tick w e sig b) 0 b (AtFirst e sig b) := by
  apply (BootPair.resetPlan hb sig).bind
  intro i x reset
  rcases reset.cases with ⟨_,_,go⟩ | ⟨_,_,_,_,_,_,_,_,_,_,report,_⟩
  · apply (reset.armedTick hb go).plan.bind
    intro _ _ armed
    apply (adminPath hb sig armed).bind
    rintro _ _ ⟨_,entry,cpu,stage⟩
    exact (entry.run hb cpu stage).bind (fromReport hb)
  apply (reset.offline hb report.pc).bind
  intro j y out
  obtain ⟨_,_,_,_,_,_,_,exit⟩ := out.caller
  obtain ⟨mac,hist,_⟩ := reportMac hb out
  have cur := out.reset.post.2.2.2.2.1
  have init := DmaRun.unused_reset (DmaRun.scheduled_boot hb out.reset.early)
    (cur.beforeTx hb) out.device
  have dev := (DmaRun.BootDevice.offline init).report hb exit.done
  have cpu := out.path.fold (fun _ v => WipeCpu b.cpu v.cpu) (resetCpu hb out.reset)
    (fun _ _ _ _ prev _ step => prev.trans (LoaderBoundary.reportCpu step.1))
  exact fromReport hb (i := i) (x := x) (up := false)
    ⟨out.caller,out.path,out.strings.ready out.reset.post.strings,out.before,out.tables,
      mac,hist,dev,cpu,offlineStage hb out⟩

end Calibration

theorem clockFirst (hb : Booted pin w e b) (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) d) :
    ∃ k, (62 ≤ k ∧ Calibration.BootReading e sig b k) ∧ k ≤ d ∧
      SlotModel.NanoTime.Sys.ClockBase e sig b k (traceWith e sig b d).cpu.external := by
  obtain ⟨_,_,path,_,start,k,lo,hi,session⟩ :=
    before_user (Calibration.boot hb sig).toPrefix (b := b) rfl covered_zero
      (fun step => step.kernel) (Nat.zero_le _) first.1
  obtain rfl := start.unique first
  rw [(path.traced (b₀ := b) rfl covered_zero).2.1]
  exact ⟨k,lo,hi,.ofSession session⟩

end Kernel.Proofs.Direct.NetRun
