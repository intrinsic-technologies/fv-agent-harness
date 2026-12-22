import Kernel.Proofs.FsSyscallOpenChanOut
import Kernel.Proofs.FamilyFilesDentsEnd
import Kernel.Proofs.ProcessDescriptorsOpen
import Kernel.Proofs.ProcessDescriptorsPid

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here)
open Assembly.Slice (LaterUser)
open SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry)
open SlotModel.FsRun.SysOpen (OpenTick OpenStep OpenChan OpenDone keepScratch
  chanInputs chanResolve)
open SlotModel.FsRun.FamilyFiles (routedFile allowedEntry Scratch)
open Kernel.Proofs.Direct.ProcessRun (field lm)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {j n k l : Nat} {i : Fin 16} {ip : Addr}

theorem tickSteps (hw : valid w) (path : Span e sig (Tick w e sig b) k a l c)
    (start : traceWith e sig b k = a) (cov : CoveredPrefix e sig b k) :
    (∀ q, FsRun.SkipsExec (traceWith e sig b) k l q) ∧
      (∀ p, Transport.bootPipe FsRun.lm (traceWith e sig b) k p →
        FsRun.KeepsPipe (traceWith e sig b) k l p) ∧ k ≤ l := by
  obtain ⟨_,_,checks⟩ := path.traced start cov
  have le := path.fold (fun t _ => k ≤ t) (Nat.le_refl _) (fun _ _ _ _ h _ _ => Nat.le.step h)
  refine ⟨fun q t lo hi _ hit => (((checks t lo hi).park hw).2.2.2.2.2.skip hit).elim,
    fun p boot => ?_,le⟩
  obtain ⟨small,_,lo0,_,cont⟩ := boot
  have u0 := cont k lo0 (Nat.le_refl _)
  have active : ∀ t, k ≤ t → t ≤ l →
      ramReadU32 (traceWith e sig b t).cpu.external (Transport.pipeAddr FsRun.lm p) = 1 := by
    intro t
    induction t with
    | zero =>
      intro lo _
      have k0 : k = 0 := by omega
      rw [k0] at u0
      exact u0
    | succ t ih =>
      intro lo hi
      by_cases eq : t+1 = k
      · rw [eq]; exact u0
      · exact (((checks t (by omega) (by omega)).park hw).2.2.2.2.2.used ⟨p,small⟩).trans
          (ih (by omega) (by omega))
  exact fun t lo hi => active t (by omega) hi

theorem openChannelsAt (src : LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (path : Span e sig (Tick w e sig b) k a l c)
    (keep : Frame (FreshKeepW i) a.cpu.external c.cpu.external)
    (rtA : FsRun.RuntimeTables w a.cpu.external) (rtC : FsRun.RuntimeTables w c.cpu.external)
    (tab : OpenChan i a.cpu.external c.cpu.external) :
    ∃ owner, FsRun.Channels (traceWith e sig b) l owner := by
  have hw := ent.selected.ready.world
  have o := ent.origin
  have stateAC (v : Fin 16) : SlotModel.Schedule.stateWord c.cpu.external v =
      SlotModel.Schedule.stateWord a.cpu.external v :=
    (FreshKeepW.word keep v (off := 688) (k := 4) (by decide) (by decide)).load
      ⟨(ProcessRun.field_workspace v (off := 688) (n := 4) (by decide)).1,
        (ProcessRun.field_workspace v (off := 688) (n := 4) (by decide)).2.1,fun _ lo hi => ⟨lo,hi⟩⟩
  have stateJA : SlotModel.Schedule.stateWord a.cpu.external i =
      SlotModel.Schedule.stateWord (traceWith e sig b j).cpu.external i :=
    ent.frame.load ((ProcessRun.field_workspace i (off := 688) (n := 4) (by decide)).mono
      fun _ hp => (Or.inl hp : Inputs _))
  have runJ : SlotModel.Schedule.stateWord (traceWith e sig b j).cpu.external i = 1 :=
    (ProcessRun.field_load (traceWith e sig b j) i (off := 688) (by decide)).trans
      (congrArg UInt32.toBitVec o.runnable)
  have liveA : Transport.live ProcessRun.lm a i := by
    have eq : (ProcessRun.field a i ProcessRun.lm.procStateOff).toBitVec = 1 :=
      (ProcessRun.field_load a i (off := 688) (by decide)).symm.trans (stateJA.trans runJ)
    change ProcessRun.field a i ProcessRun.lm.procStateOff = 1 ∨ _
    exact .inl (UInt32.toBitVec_inj.mp eq)
  obtain ⟨owner,ch⟩ := src.user.system.channels
  obtain ⟨rolesK,chK⟩ := call.pidRegistry pre ch
  have wide : Span e sig (WideTick w e sig b) k a l c := path.map fun _ _ _ _ _ t => .inl t
  have roles := SlotModel.FaultDispatch.RolesCut.span_roles wide ent.state ent.covered
    (fun hit _ => ⟨(hit.lite hw).2.1,(hit.lite hw).2.2.1⟩) rolesK
  have leK := SlotModel.FaultDispatch.RolesCut.span_le pre
  obtain ⟨skips,keeps,le⟩ := tickSteps hw path ent.state ent.covered
  obtain ⟨_,stop,_⟩ := path.traced ent.state ent.covered
  have seen : ∃ u ≤ k, (traceWith e sig b u).cpu.CPL = 3 :=
    ⟨j,by omega,src.user.cpu.ready.slot.user.cpl⟩
  have prior : ∀ v, Transport.live FsRun.lm (traceWith e sig b l) v →
      Transport.live FsRun.lm (traceWith e sig b k) v := by
    rw [stop,ent.state]
    intro v live
    by_cases eq : v = i
    · subst eq; exact liveA
    · exact RunGuardCold.parkLive (nr := 0) (.inl (stateAC v)) live
  exact ⟨owner,SlotModel.FsRun.SysOpen.openChannels (w := w) (by rw [ent.state,stop]; exact tab)
    (by rw [ent.state]; exact rtA) (by rw [stop]; exact rtC) chK seen le skips keeps prior
    fun v alive old => (roles.boot v alive old.1).1⟩

theorem openFixedAt (src : LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (path : Span e sig (Tick w e sig b) k a l c)
    (rtA : FsRun.RuntimeTables w a.cpu.external) (rtC : FsRun.RuntimeTables w c.cpu.external)
    (tab : OpenChan i a.cpu.external c.cpu.external)
    (number : regRax (traceWith e sig b j).cpu = 4)
    (excluded : ∀ q : Fin 16, q.val < 3 → q ≠ 1 → q ≠ i) :
    ProcessDescriptors.Fixed Kernel.Proofs.selectedKernel (traceWith e sig b) l := by
  have hw := ent.selected.ready.world
  have leK := SlotModel.FaultDispatch.RolesCut.span_le pre
  obtain ⟨_,keeps,le⟩ := tickSteps hw path ent.state ent.covered
  obtain ⟨_,stop,_⟩ := path.traced ent.state ent.covered
  have seen : ∃ u ≤ k, (traceWith e sig b u).cpu.CPL = 3 :=
    ⟨j,by omega,src.user.cpu.ready.slot.user.cpl⟩
  have privileged := BlockFrame.KernelSpan.span ent.state ent.covered path
    (fun hit => (hit.park hw).1.1.kernel)
  have caller := BlockFrame.Mutator.pid call pre (by
    change (regRax (traceWith e sig b j).cpu).toNat ∈ _
    rw [number]
    decide)
  have fixK := ProcessDescriptors.Fixed.pidRegistry call pre src.user.system.fixed
  exact fixK.openChan (w := w) seen le privileged.inside (caller.extend le privileged)
      (by rw [ent.state,stop]; exact tab)
    (by rw [ent.state]; exact rtA) (by rw [stop]; exact rtC) keeps excluded

end Kernel.Proofs.Direct.RunGuardCold.Fresh
