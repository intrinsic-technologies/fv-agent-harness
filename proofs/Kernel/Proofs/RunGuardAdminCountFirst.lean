import Kernel.Proofs.RunGuardAdminCountBoot
import Kernel.Proofs.AssemblySliceJoined

namespace Kernel.Proofs.Direct.NetRun.AdminCount
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open KeyHandoff RunGuardCold
open Assembly.Slice (Installed installReported)
open Console.Report (NicFields)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {up : Bool}
  {b x y : PlatformState} {i j n : Nat}

theorem fields (a : AdminCount x) (fr : Frame NicFields x.cpu.external y.cpu.external) :
    AdminCount y := by
  refine a.framed ?_ (fun off => (Console.Report.flagFrame fr).trans off)
  apply fr.mono
  intro p hp
  unfold Window at hp
  unfold NicFields Window
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem install (hw : valid w) (out : Installed w e sig b up i x j y) :
    Frame NicFields x.cpu.external y.cpu.external := by
  obtain ⟨_,_,_,_,hand,_,_,_,_,_,_,_,_,_,_,ret,keep,_⟩ := out
  obtain ⟨_,_,_,_,_,_,start,entry⟩ := ret.via
  have input : ∀ p, NicFields p → Inputs p := by
    have area : Inside Inputs 0x62a9c6 28 := by direct_guard []
    exact fun p hp => area.2.2 p hp.1 hp.2
  refine Frame.trans (hand.console.consoleNic.mono ?_) (Frame.trans (keep.mono ?_)
    (Frame.trans (start.frame.mono ?_) (entry.frame.mono ?_)))
  · intro p hp
    unfold NicFields Window at hp
    unfold Window
    omega
  · intro p hp
    refine ⟨Inputs.stable hw (input p hp),?_,?_,?_⟩
    · change ¬ (0xbc3ef0000 ≤ p.toNat ∧ p.toNat < 0xbc3ef1000)
      unfold NicFields Window at hp
      omega
    all_goals unfold NicFields Window at hp; unfold Window; omega
  · intro p hp
    refine ⟨input p hp,?_,?_,?_⟩
    all_goals unfold NicFields Window at hp
    · unfold SlotModel.Schedule.offStack Window; omega
    · unfold Window; omega
    · unfold Window; omega
  · intro p hp
    refine ⟨input p hp,?_⟩
    change (¬ Window 0x123ff50 176 p) ∧ ¬ Window 0x20d4dc 4 p
    unfold NicFields Window at hp
    unfold Window
    omega

theorem launchPlan (hb : Booted pin w e b) (out : AdminReported w e sig b i x up j y)
    (count : AdminCount y) :
    Resume.Plan e sig (Assembly.Tick w e sig b) j y (fun l c =>
      Kernel.Proofs.Checked.FirstUser (traceWith e sig b) l ∧ AdminCount c) := by
  obtain ⟨_,_,_,_,ret,_,_,exit⟩ := out.caller
  apply (installReported hb exit (ret.start hb).bp out.strings
    out.before out.tables out.mac out.hist out.device out.cpu out.stage).weaken
  exact fun done => ⟨(done.pairedEntry hb).first,count.fields (install hb.1 done)⟩

theorem resetPlan (hb : Booted pin w e b) (sig : SignalSchedule) :
    Resume.Plan e sig (Assembly.Tick w e sig b) 0 b (fun l c =>
      Kernel.Proofs.Checked.FirstUser (traceWith e sig b) l ∧ AdminCount c) := by
  apply (BootPair.resetPlan hb sig).bind
  intro i x reset
  rcases reset.cases with ⟨_,_,go⟩ | ⟨_,_,_,_,_,_,_,_,_,_,report,_⟩
  · apply (reset.armedTick hb go).plan.bind
    intro _ _ armed
    apply (armedReportCount hb armed).bind
    rintro k a ⟨⟨_,entry,cpu,stage⟩,count⟩
    apply (entry.run hb cpu stage).bind
    intro _ _ out
    obtain ⟨_,_,_,_,_,_,_,exit⟩ := out.caller
    exact launchPlan hb out (count.fields (exit.done.frame.mono (Console.Report.fieldsKept hb.1)))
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
  have res : AdminReported w e sig b i x false j y :=
    ⟨out.caller,out.path,out.strings.ready out.reset.post.strings,out.before,out.tables,
      mac,hist,dev,cpu,offlineStage hb out⟩
  have down := exit.done.status.published.1
  rw [exit.done.pos.atIndex] at down
  exact launchPlan hb res (.offline down)

theorem first (hb : Booted pin w e b) (user : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) n) :
    AdminCount (traceWith e sig b n) := by
  obtain ⟨_,_,path,_,start,count⟩ := before_user (resetPlan hb sig).toPrefix (b := b) rfl
    covered_zero (fun step => step.kernel) (Nat.zero_le _) user.1
  obtain rfl := start.unique user
  rw [(path.traced (b₀ := b) rfl covered_zero).2.1]
  exact count

end Kernel.Proofs.Direct.NetRun.AdminCount
