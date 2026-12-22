import Kernel.Proofs.FamilyWait4BlockedPlan
import Kernel.Proofs.ScheduleRunParkWakeFacts
import Kernel.Proofs.ScheduleRunWaitingFrame
import Kernel.Proofs.AssemblyRowPlan
import Kernel.Proofs.RunGuardAnswerPick
import Kernel.Proofs.RunGuardCost

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Blocked
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (UserResources PeerReply PeerImage PeerStatus ParkedRetry PeerState CheckedTick
  StrongTick StrongCosted MayPark)
open SlotModel.SysTransition (stateCell raxCell Reply BlockedAt AnswerWords SavedFrame slotNum slotWord)
open SlotModel.Schedule (current stateWord WakeOutside)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y d : PlatformState} {i : Fin 16} {j k l : Nat} {m n : Ram}

structure Ready (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (j : Nat) (k : Nat) (x : PlatformState) : Prop where
  history : ∃ t a cost, Assembly.Here w e sig b t a ∧ 0 < cost ∧
    Span e sig (CheckedTick w e sig b) t a k x ∧ t+cost ≤ k
  seen : ∃ t ≤ k, (traceWith e sig b t).cpu.CPL = 3
  reply : Reply i (view x)
  ret : memLoad x.cpu.external 0x123ff48 64 = 0x2070b2
  block : regRax x.cpu = KernelObjects.Dispatch.kBlock
  active : current x.cpu.external = (slotNum i).setWidth 32
  runnable : stateWord x.cpu.external i = 1
  retry : ParkedRetry i (traceWith e sig b j) x.cpu.external
  words : ∃ origin r, AnswerWords i origin r x.cpu.external
  selected : SlotModel.Selected w e i x
  data : UserAccess.OrdinaryData x.cpu
  conditions : UserRun.Conditions w sig k x
  common : Assembly.Commons w e sig b k x
  registered : RunService.Registration e sig b k x
  peers : PeerState i x
  resources : UserResources w x

namespace Ready
variable (p : Ready w e sig b i j k x)
include p

theorem boot : Booted pin w e b := by
  obtain ⟨_,_,_,entry,_⟩ := p.history
  exact entry.boot

theorem covered : CoveredPrefix e sig b k := by
  obtain ⟨_,_,_,entry,_,path,_⟩ := p.history
  exact (path.traced entry.atIndex entry.covered).1

theorem actual : traceWith e sig b k = x := by
  obtain ⟨_,_,_,entry,_,path,_⟩ := p.history
  exact (path.traced entry.atIndex entry.covered).2.1

theorem edges : Span e sig (RunEdge w e sig) 0 b k x := by
  obtain ⟨_,_,_,entry,_,path,_⟩ := p.history
  exact entry.inv.1.trans (path.map fun _ _ _ _ _ hit => hit.1.step)

theorem saved : PeerReply x.cpu.external i := ⟨p.peers.mode,p.words⟩

theorem waitingScan : WaitingScan w e sig b k x (some i) 0x2070b2 := by
  have word := (by decide +kernel : ∀ v : Fin 16,
    (slotNum v).setWidth 32 = slotWord (some v)) i
  have live : ProcessRun.field x i ProcessRun.lm.procStateOff = 1 :=
    UInt32.toBitVec_inj.mp ((ProcessRun.field_load x i (off := 688) (by decide)).symm.trans p.runnable)
  have sel := p.selected
  refine ⟨p.boot,p.covered,p.actual,p.edges,p.seen,sel.ready,.inl ⟨.inl rfl,sel.kernel⟩,
    sel.root,⟨p.active.trans word,p.peers.active.root,Schedule.installed_of_image sel.image _⟩,
    p.peers.owned.trans word,?_,sel.system,sel.image,sel.off,p.data,p.conditions.prior,
    fun _ _ => p.conditions.mxcsr,p.registered,p.common,p.resources,?_⟩
  · intro v eq
    obtain rfl := Option.some.inj eq
    exact .inl live
  intro v hv
  by_cases eq : v = i
  · subst v
    exact ⟨p.peers.active,.saved p.runnable p.saved⟩
  exact p.peers.peer v eq hv
end Ready

omit [Kernel.Proofs.NetworkConfig] in
theorem blockOutside (fr : Frame Inputs (memStore m (stateCell i) 2#32) n) :
    Frame (WakeOutside i) m n := by
  have st := SlotModel.SysTransition.state_nat i
  have sf := ProcessRun.field_nat i (off := 688) (by decide)
  refine Frame.trans ?_ (fr.mono fun _ hp => hp.1)
  refine Frame.afterWrite _ _ _ (.refl _) (by omega) ?_
  intro p hp lo hi
  obtain ⟨_,_,h3⟩ := hp
  unfold Window at h3
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem modeWake (i : Fin 16) : Inside (WakeOutside i) (SlotModel.Schedule.modeAddr i) (32/8) := by
  have pm := SlotModel.Schedule.ParkedBytes.mode i
  have mn := SlotModel.Schedule.mode_nat i
  have rn := SlotModel.SysTransition.rax_nat i
  have sf := ProcessRun.field_nat i (off := 688) (by decide)
  refine ⟨pm.1,pm.2.1,fun p lo hi => ⟨(SlotModel.Schedule.HeldBytes.ofParked (pm.2.2 p lo hi)).input,
    ?_,?_⟩⟩
  · unfold Window
    omega
  · unfold Window
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem answerSaved {t : View} {r : Addr} (h : Frame (SavedFrame i) m n)
    (a : AnswerWords i t r m) : AnswerWords i t r n := by
  intro k hk
  apply (a k hk).frame h
  have region : Inside (Window (Schedule.procTF i).toNat 176) (Schedule.procTF i) 176 :=
    ⟨(Direct.Schedule.procTF_inside i).1,(Direct.Schedule.procTF_inside i).2.1,
      fun _ lo hi => ⟨lo,hi⟩⟩
  exact (region.sub (8*k) 8 (by omega)).byte

theorem scanBlocked {old : PlatformState} (h : WaitingScan w e sig b k x (some i) 0x2070b2)
    (path : Span e sig (Tick w e sig) k x l y) (sel : SlotModel.Selected w e i y)
    (kept : SlotModel.Kept x y) (data : SlotModel.DataKept x y) (mx : y.cpu.MXCSR = x.cpu.MXCSR)
    (blocked : BlockedAt i x y) (run : stateWord x.cpu.external i = 1)
    (reply : PeerReply x.cpu.external i) (retry : ParkedRetry i old x.cpu.external) :
    ParkedCaller w e sig b i l y := by
  have hw : valid w := h.boot.1
  have outside : Frame (WakeOutside i) x.cpu.external y.cpu.external := blockOutside blocked.stored
  have steps : Span e sig (SlotModel.KernelChecked w e sig) k x l y :=
    path.map fun _ _ _ _ _ hit => hit.kernel
  have state : stateWord y.cpu.external i = 2 :=
    (ProcessRun.field_load y i (off := 688) (by decide)).trans (congrArg UInt32.toBitVec blocked.state)
  have live : ∀ v, Transport.live ProcessRun.lm y v ↔ Transport.live ProcessRun.lm x v := by
    intro v
    rw [SlotModel.ProcessRun.Orphan.frame_live (c := y) (.refl _) v,
      SlotModel.ProcessRun.Orphan.frame_live (c := x) (.refl _) v]
    change (stateWord y.cpu.external v = 1 ∨ stateWord y.cpu.external v = 2) ↔
      stateWord x.cpu.external v = 1 ∨ stateWord x.cpu.external v = 2
    by_cases eq : v = i
    · subst v
      exact iff_of_true (.inr state) (.inl run)
    have same : stateWord y.cpu.external v = stateWord x.cpu.external v :=
      (ParkWake.other outside eq).state
    rw [same]
  obtain ⟨cov,atY,_⟩ := path.traced h.actual h.covered
  obtain ⟨dev,reg⟩ := h.common.device.guarded h.boot h.covered
    (path.map fun _ _ _ _ _ hit => hit.guarded hw) (ParkWake.driver outside) h.registered
  have roles := SlotModel.FaultDispatch.RolesCut.span_roles path h.actual h.covered
    (fun hit _ => ⟨hit.role,hit.skip⟩) h.common.roles
  have files := path.fold (fun _ c => Frame Registry.fileBytes x.cpu.external c.cpu.external)
    (.refl _) fun _ _ _ _ prev _ hit => prev.trans hit.files
  obtain ⟨fds,bal,ends,same⟩ := FsRun.file_fields h.common.files h.common.balanced h.common.ends
    files sel.ready.present
  obtain ⟨owners,ch⟩ := h.common.channels
  have channels := FsRun.Channels.of_span ch h.seen h.actual h.covered path
    (fun _ _ _ _ hit => .of_frame hit.skip hit.files) same (fun v now => (live v).mp now) roles
  have fixL := ProcessDescriptors.Fixed.of_spanC h.common.fixed h.seen h.actual h.covered path
    (fun _ _ _ _ hit => ⟨.of_frame hit.skip hit.files,hit.kernel.priv.1⟩) same (fun v now => (live v).mp now) roles
  have res : UserResources w y := by
    obtain ⟨io,dma⟩ := SlotModel.Schedule.resourceKernel hw h.resources.io h.resources.dma steps
    refine h.resources.transfer
      (h.resources.tables.of_present (ParkWake.tables outside) sel.ready.present) io
      (outside.mono ?_) dma ?_ ?_
    · intro p hp
      unfold Window at hp
      exact ParkWake.low i (by omega) (by omega)
    · intro v now
      exact .inl ⟨(live v).mp now,
        outside.load (n := 32) (ParkWake.field i v (off := 724) (by decide) (by decide))⟩
    intro v now
    apply (h.resources.brk v ((live v).mp now)).frame
    apply outside.mono
    intro p hp
    have := SlotModel.SysTransition.rax_nat i
    have := ProcessRun.field_nat i (off := 688) (by decide)
    unfold UserAlloc.brkArea Window at hp
    refine ⟨SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩),?_⟩
    unfold Window
    by_cases eq : v.val = i.val <;> omega
  obtain ⟨t,tle,cpl⟩ := h.seen
  refine ⟨⟨h.boot,cov,atY,h.edges.trans (path.map fun _ _ _ _ _ hit => hit.kernel.run),
    ⟨t,Nat.le_trans tle (SlotModel.FaultDispatch.RolesCut.span_le path),cpl⟩,sel.ready,
    .inl ⟨.inl rfl,sel.kernel⟩,kept.root.trans h.cr3,ParkWake.restore outside h.root sel.image,
    (ParkWake.owned outside).trans h.owner,?_,sel.system,sel.image,?_,
    h.data.transfer data.ds data.es data.fs data.gs,h.prior.block steps,
    fun v eq => by rw [mx]; exact h.mxcsr v eq,reg,
    ⟨roles,⟨owners,channels⟩,fds,bal,ends,h.common.tables.trans (UserRun.TableFrame.block steps),
      SlotModel.KernelChecked.memory steps h.ready sel.ready kept h.common.memory,dev,fixL⟩,res,?_⟩,
    blocked.toAtSchedule,state⟩
  · intro v eq
    obtain rfl := Option.some.inj eq
    exact (live i).mpr (h.active i rfl)
  · rw [data.debugctl]
    exact h.off
  intro v now
  obtain ⟨image,status⟩ := h.peers v ((live v).mp now)
  refine ⟨ParkWake.image outside image,?_⟩
  by_cases sameSlot : v = i
  · subst v
    obtain ⟨origin,r,words⟩ := reply.words
    exact .blocked state ⟨(outside.load (n := 32) (modeWake _)).trans reply.mode,origin,r,
      answerSaved (blocked.savedFrame _) words⟩ (retry.frame (blocked.savedFrame _))
  exact status.frame (ParkWake.other outside sameSlot)

end Kernel.Proofs.Direct.RunGuardCold.Blocked
