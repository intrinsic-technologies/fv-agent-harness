import Kernel.Proofs.ScheduleRunQueueReloadMemory
import Kernel.Proofs.ProcessDescriptorsExit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here)
open Assembly.Slice (UserResources PeerFrame LaterUser)
open SlotModel.SysTransition (ExitRecord procWord)
open SlotModel.Schedule (FreshStep FreshVisit RestartVisit)
open NetRun.DenialVisit (Answer using_of_user)
open Schedule (Logged)
open Registry.PC.ReturnJournal (Extra)
open SlotModel.SysTransition (SavedFrame CanResume)
open ReturnLog (TransferFrame savedPlan freshPlan)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b x : PlatformState} {ret ip sp : Addr} {i : Fin 16}

structure ReloadKeep (x y : PlatformState) : Prop extends RankedKeep x y where
  queue : ReloadFrame x y

omit [Kernel.Proofs.NetworkConfig] in
theorem ReloadKeep.trans {y z : PlatformState} (h : ReloadKeep x y) (next : ReloadKeep y z) :
    ReloadKeep x z :=
  ⟨h.toRankedKeep.trans next.toRankedKeep,Frame.trans h.queue next.queue⟩

def ReloadResult (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b x : PlatformState)
    (k : Nat) : Resume.Post := fun l y => FaultAnswer w e sig b x k l y ∧ ReloadKeep x y

theorem AnswerRestore.validQueueKept (p : AnswerRestore w e sig b i ret k x)
    (resources : UserResources w x) (ok : CanResume i x.cpu.external) (ready : RankedVisitInputs x) :
    Resume.PlanCost e sig (RankedKnown w e sig) 153 k x (ReloadResult w e sig b x k) := by
  obtain ⟨cov,atX,_⟩ := p.edges.traced (b₀ := b) rfl covered_zero
  have cert := Registry.PC.ReturnJournal.Checked.SlotModel.SysTransition.FastSelection.reload
    p.start ok
  have plan := savedPlan (P := Extra) p (fun _ hp => hp.input) (ReturnLog.ofFiltered cert)
  apply (ReturnLog.savedKnown p.boot atX ready plan.history).weaken
  rintro l y ⟨log,_,res,cpu⟩
  have path := log.map (Q := ExitRecord w e sig i (procWord i x.cpu.external 19))
    fun _ _ _ _ _ s => ReturnLog.Saved.record p.boot.1 s
  have cut := p.common.device.exitInterval p.boot cov path p.registered
  have frame := RunService.fast_frame p.boot.1 (.refl _) res
  have device := cut.finish (frame.mono fun _ hp => .inl hp)
  obtain ⟨owners,channels⟩ := p.common.channels
  have old : Registry.ChannelState (traceWith e sig b) k owners :=
    ⟨p.seen,p.common.roles,channels⟩
  have next := SlotModel.SysTransition.ExitRecord.channels path atX cov old
  have fixN := ProcessDescriptors.Fixed.exitRecord path p.seen atX cov p.common.fixed
  have tables := p.common.tables.trans (SlotModel.ExitStep.tables (ExitRecord.path path))
  have user := FsRun.sysret_user p.common.files p.common.balanced p.common.ends
    p.active p.owner.runnable p.boot.1 res cpu next.roles next.channels tables device fixN
  have full := p.edges.trans (path.map (Q := RunEdge w e sig)
    fun _ _ _ _ _ step => (ExitRecord.tick step b).step)
  have cur := user.cpu.sinceBoot p.boot full
  have here : Here w e sig b l y :=
    ⟨p.boot,cur.covered,cur.atIndex,⟨cur.inv.1,.stop (.user user)⟩,cur.intact,cur.cfg⟩
  have arrived : LaterUser w e sig b l y i :=
    ⟨user,cut.registration,p.peers.fast p.boot.1 p.owner res,resources.fast p.boot path res⟩
  have saved : Frame (SavedFrame 0) x.cpu.external y.cpu.external := by
    obtain ⟨_,restore,fr⟩ := res.copied p.boot.1
    exact (restore.frame.mono (Q := SavedFrame 0) fun _ hp => serviceSavedRestore hp i).trans
      (fr.mono fun _ hp => SavedFrame.input hp)
  have queue : ReloadFrame x y := by
    intro q hp
    exact hp.elim (frame q) (RunService.tx_fast p.boot.1 (.refl _) res q)
  refine ⟨⟨.inl (.inl ⟨here,i,arrived⟩),?_⟩,
    ⟨⟨.saved p.boot (restoreDma p.boot atX) log,saved⟩,queue⟩⟩
  intro q old _
  rw [atX] at old
  by_cases same : q = i
  · subst q
    exact ⟨fun _ => res.rax.trans old.2.1,fun no => absurd (using_of_user cpu) no⟩
  have fr := PeerFrame.fast p.boot.1 res same
  exact Answer.other cpu same ⟨fr.state.trans old.1,old.2.peer fr⟩

theorem ParkLanding.freshQueueKept (p : ParkLanding w e sig b i ret k x)
    (ctx : RoleLoader.Context x.cpu.external i ip sp) (lo : ip.toNat < 2^47) (hi : sp.toNat < 2^47)
    (ready : RankedVisitInputs x) :
    Resume.PlanCost e sig (RankedKnown w e sig) 157 k x (ReloadResult w e sig b x k) := by
  obtain ⟨_,atX,_⟩ := p.edges.traced (b₀ := b) rfl covered_zero
  have cert : Registry.PC.ReturnJournal.Cert 156 (view x) (TransferFrame i ret ip sp (view x)) := by
    have r := p.start
    rcases p.allowed with rfl | rfl
    · exact Registry.PC.ReturnJournal.Checked.SlotModel.Schedule.fresh_return (x := view x)
        r.pc r.saved.off r.saved.tf r.sp p.outer ctx lo hi
    exact Registry.PC.ReturnJournal.Checked.SlotModel.Schedule.restart_return (x := view x)
      r.pc r.saved.off r.saved.tf r.sp p.outer ctx lo hi
  have plan := freshPlan (k := k) (sig := sig) (P := Extra) p.boot.2.1 p.selected p.ordinary lo
    (fun _ hp => hp.input) (ReturnLog.ofFiltered cert)
  apply (ReturnLog.freshKnown p.boot atX ready plan.history).weaken
  rintro l y ⟨log,_,out⟩
  have path := log.map (Q := Logged e sig (FreshStep w e sig)) fun _ _ _ _ _ s => ReturnLog.Fresh.record s
  obtain ⟨here,user,saved,peers⟩ : Here w e sig b l y ∧ LaterUser w e sig b l y i ∧
      Frame (SavedFrame 0) x.cpu.external y.cpu.external ∧
      ∀ q, q ≠ i → PeerFrame q x.cpu.external y.cpu.external := by
    rcases p.allowed with rfl | rfl
    · have visit : FreshVisit w e sig i ip sp k x l y := out
      obtain ⟨here,user⟩ := p.firstArrival ctx path visit
      exact ⟨here,user,serviceSavedImage (i := 0) (visit.savedImageFrame 0),
      fun _ ne => freshFrame visit (Ne.symm ne)⟩
    have visit : RestartVisit w e sig i ip sp k x l y := out
    obtain ⟨here,user⟩ := p.restarted.restartArrival ctx path visit
    exact ⟨here,user,serviceSavedImage (i := 0) (visit.savedImageFrame 0),
      fun _ ne => restartFrame visit (Ne.symm ne)⟩
  refine ⟨⟨.inl (.inl ⟨here,i,user⟩),?_⟩,
    ⟨⟨.fresh p.boot (restoreDma p.boot atX) log,saved⟩,queueFreshFrame p.boot.1 out⟩⟩
  intro q old _
  rw [atX] at old
  have ne : q ≠ i := by
    rintro rfl
    exact absurd (old.2.2.symm.trans ctx.mode) (by decide)
  have fr := peers q ne
  exact Answer.other user.user.cpu ne ⟨fr.state.trans old.1,old.2.peer fr⟩

end Kernel.Proofs.Direct.RunGuardCold
