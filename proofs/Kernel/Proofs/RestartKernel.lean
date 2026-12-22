import Kernel.Proofs.RestartTiming
import Kernel.Proofs.RestartUserFrames
import Kernel.Proofs.ProcessSwitchRestart

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeVisit.Restart
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open ProcessSwitch hiding Frames Restart
open Registry.PC.ReturnJournal (Extra)
open SlotModel.Schedule (stateWord RoundEntry)
open SlotModel.SysTransition (CanResume)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k t l : Nat} {u : Option (Fin 16)} {i : Fin 16}
  {ret ip sp : Addr} {o : StepObs}

def ReleaseCounts : Prop :=
  ∀ {w e sig g i k x y o}, ReleaseTraceTick w e sig g i k x y o → Still x y

structure RejectionReads : Prop where
  kernel : ∀ {w e sig b i ret k x m l y v},
    RejectedPick w e sig b i ret k x m l y → v ≠ i →
      Frame (UserState.Reads v) x.cpu.external y.cpu.external
  trap : ∀ {w e sig b x i ret l f m g q d v},
    TrapFailure w e sig b x i ret l f m g → TrapReaped w e sig i m g q d → v ≠ i →
      Frame (UserState.Reads v) f.cpu.external d.cpu.external

def AllFrames (x y : PlatformState) : Prop :=
  ∀ v, Frame (IssueBytes v) x.cpu.external y.cpu.external ∧
    Frame (UserState.Reads v) x.cpu.external y.cpu.external

theorem AllFrames.installed {owner : Fin 16} (inst : Installed w e sig b x i owner ret l y)
    (path : Span e sig (ParkInstallTick e sig (Schedule.ChangeDetail w e sig owner)) k x l y) :
    AllFrames x y :=
  fun v => ⟨inst.frame.mono (fun _ hp => SlotModel.Schedule.ChangeBytes.held owner (j := v)
    (ProcessSwitch.IssueBytes.held hp)),inst.reads path v⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem AllFrames.preserved (fr : PreservedSlots x y) : AllFrames x y :=
  fun v => ⟨(fr.peer v).held.mono (fun _ hp => IssueBytes.held hp),fr.reads v⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Frames.prepend {z : PlatformState} (after : Frames y z) (before : AllFrames x y) :
    Frames x z := by
  intro v live
  obtain ⟨words,reads⟩ := after v live
  exact ⟨(before v).1.trans words,(before v).2.trans reads⟩

theorem rejectedFrames (reads : RejectionReads) {m : Nat}
    (pick : RejectedPick w e sig b i ret k x m l y) : Frames x y := by
  intro v live
  obtain ⟨ne,old⟩ := (pick.survivors v).mp live
  exact ⟨(rejectedSurvivor pick ne old).mono (fun _ hp => IssueBytes.survivor hp),
    reads.kernel pick ne⟩

theorem trapFrames (reads : RejectionReads) {f g : PlatformState} {m : Nat}
    (failure : TrapFailure w e sig b x i ret k f m g) (out : TrapReaped w e sig i m g l y) :
    Frames f y := by
  intro v live
  obtain ⟨ne,old⟩ := (out.live v).mp live
  exact ⟨(trapSurvivor failure out ne (failure.original v old)).mono (fun _ hp => IssueBytes.survivor hp),
    reads.trap failure out ne⟩

def Rescan (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (x : PlatformState) (t : Nat) : Prop :=
  ∃ d y, k < d ∧ d ≤ t ∧ WaitingScan w e sig b d y none 0x2071d0 ∧
    RoundEntry 0x2071d0 (view y) ∧ Frames x y

theorem Rescan.earlier (h : Rescan w e sig b l y t) (le : k ≤ l) (fr : AllFrames x y) :
    Rescan w e sig b k x t := by
  obtain ⟨d,c,lo,hi,scan,start,kept⟩ := h
  exact ⟨d,c,Nat.lt_of_le_of_lt le lo,hi,scan,start,kept.prepend fr⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Still.filtered (fr : Frame Registry.PC.ReturnJournal.kept x.cpu.external y.cpu.external) :
    Still x y :=
  Still.files (fr.mono fun _ hp => .inl (.inr hp))

theorem Still.reclaim (release : ReleaseCounts) (hw : valid w)
    (step : ReclaimOccupied w e sig i k x y o) : Still x y := by
  cases step.1 with
  | journal h => exact Still.files (h.frame.mono fun _ hp => .inl (.inr hp))
  | release h => exact release h
  | unmap h => exact Still.files ((h.frame hw).mono fun _ hp => .inl (.inr hp))
  | orphan h => exact Still.files (h.detail.frame.mono fun _ hp => .inl hp)

private theorem noFresh (stop : Cut e sig b k t) (p : ParkLanding w e sig b i ret k x)
    (ctx : RoleLoader.Context x.cpu.external i ip sp) (lo : ip.toNat < 2^47)
    (hi : sp.toNat < 2^47) : False := by
  obtain ⟨cov,atX,_⟩ := p.edges.traced (b₀ := b) rfl covered_zero
  have cert : Registry.PC.ReturnJournal.Cert 156 (view x)
      (ReturnLog.TransferFrame i ret ip sp (view x)) := by
    have r := p.start
    rcases p.allowed with rfl | rfl
    · exact Registry.PC.ReturnJournal.Checked.SlotModel.Schedule.fresh_return (x := view x)
        r.pc r.saved.off r.saved.tf r.sp p.outer ctx lo hi
    exact Registry.PC.ReturnJournal.Checked.SlotModel.Schedule.restart_return (x := view x)
      r.pc r.saved.off r.saved.tf r.sp p.outer ctx lo hi
  have plan := ReturnLog.freshPlan (k := k) (sig := sig) (P := Extra) p.boot.2.1 p.selected
    p.ordinary lo (fun _ hp => hp.input) (ReturnLog.ofFiltered cert)
  obtain ⟨d,c,lower,upper,path,act,out⟩ := stop.byChange plan
    (fun step => Still.filtered (step.keeps p.boot.1)) atX cov
  have logged := path.map (Q := Schedule.Logged e sig (SlotModel.Schedule.FreshStep w e sig))
    fun _ _ _ _ _ step => ReturnLog.Fresh.record step
  apply stop.noUser (by omega : k ≤ d) upper act
  rcases p.allowed with rfl | rfl
  · exact (p.firstArrival ctx logged out).2.user.cpu.ready.slot.user.cpl
  exact (p.restarted.restartArrival ctx logged out).2.user.cpu.ready.slot.user.cpl

private theorem noSaved (stop : Cut e sig b k t) (p : AnswerRestore w e sig b i ret k x)
    (ok : CanResume i x.cpu.external) : False := by
  obtain ⟨cov,atX,_⟩ := p.edges.traced (b₀ := b) rfl covered_zero
  have cert := Registry.PC.ReturnJournal.Checked.SlotModel.SysTransition.FastSelection.reload p.start ok
  have plan := ReturnLog.savedPlan (P := Extra) p (fun _ hp => hp.input) (ReturnLog.ofFiltered cert)
  obtain ⟨d,c,lo,hi,_,act,_,cpu⟩ := stop.byChange plan
    (fun step => Still.filtered (step.keeps p.boot.1)) atX cov
  exact stop.noUser (by omega) hi act cpu.ready.slot.user.cpl

theorem landing (release : ReleaseCounts) (reads : RejectionReads) (stop : Cut e sig b k t)
    (p : ParkLanding w e sig b i ret k x) : Rescan w e sig b k x t := by
  cases (p.peers i (.inl p.owner.runnable)).2 with
  | blocked wait _ _ => exact absurd (wait.symm.trans p.run) (by decide)
  | fresh _ ctx lo hi => exact (noFresh stop p ctx lo hi).elim
  | saved _ reply =>
    have answer := p.saved reply
    have bad : ¬ CanResume i x.cpu.external := noSaved stop answer
    obtain ⟨cost,pos,plan⟩ := answer.reclaimOccupied p.resources bad
    obtain ⟨cov,atX,_⟩ := p.edges.traced (b₀ := b) rfl covered_zero
    obtain ⟨d,c,lo,hi,_,_,out⟩ := stop.byChange plan
      (fun step => Still.reclaim release p.boot.1 step) atX cov
    exact ⟨d,c,by omega,hi,reclaimedScan answer out,out.pick.start,rejectedFrames reads out.pick⟩

theorem kernelSelection (release : ReleaseCounts) (reads : RejectionReads) (stop : Cut e sig b k t)
    (p : ParkFacts w e sig b u ret false k x)
    (kernel : SlotModel.KernelState x) (allowed : ret = 0x2070b2 ∨ ret = 0x2071d0)
    (pick : ParkChoice i ret (view x)) (run : stateWord x.cpu.external i = 1) :
    Rescan w e sig b k x t := by
  obtain ⟨owner,cost,_,plan⟩ := install p kernel allowed pick run
  obtain ⟨d,c,lo,hi,path,_,inst⟩ := stop.byChange plan (fun step => Still.files step.1.1.2.files)
    p.actual p.covered
  have lower : k ≤ d := by omega
  exact (landing release reads (stop.tail lower hi) inst.landing).earlier lower
    (AllFrames.installed inst path)

end Kernel.Proofs.Direct.ProcessPipeVisit.Restart
