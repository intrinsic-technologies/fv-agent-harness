import Kernel.Proofs.ScheduleRunParkVisit
import Kernel.Proofs.RunGuardPhysicalIdlePlan
import Kernel.Proofs.RunServiceRecorded
import Kernel.Proofs.ScheduleRunParkDispatchTrace

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions

open NetRun.DenialVisit (DormantFds)
open SlotModel.EgressRun.Filter (Template)
open SlotModel.Schedule (stateWord ParkedBytes HeldBytes held_words ChangeBytes
  WakeOutside wake_outside wakeRam)
open SlotModel.SysTransition (SavedFrame RetryWords rax_nat)
open SlotModel.ProcessRun (fdBytes same_entry)
open Schedule (ChangeDetail procTF_nat)
open RunService (GuardedCpu)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 440000
set_option pp.structureInstances false

structure ParkEndpoint (x y : PlatformState) : Prop where
  filter : Frame (Window 0x62a9c0 22) x.cpu.external y.cpu.external
  online : ¬ Tx.nicOffline KernelLinkMap.pinned y → ¬ Tx.nicOffline KernelLinkMap.pinned x
  dormant : DormantFds x.cpu.external → DormantFds y.cpu.external

structure ParkSlot (i : Fin 16) (x y : PlatformState) : Prop where
  state : stateWord y.cpu.external i = stateWord x.cpu.external i
  saved : Frame (SavedFrame i) x.cpu.external y.cpu.external

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z old : PlatformState} {k l : Nat} {i v : Fin 16} {dest : Option (Fin 16)}
  {p : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem ParkEndpoint.refl (x : PlatformState) : ParkEndpoint x x :=
  ⟨.refl _,id,id⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ParkEndpoint.trans (a : ParkEndpoint x y) (c : ParkEndpoint y z) : ParkEndpoint x z :=
  ⟨a.filter.trans c.filter,fun up => a.online (c.online up),fun h => c.dormant (a.dormant h)⟩

theorem ParkEndpoint.template (h : ParkEndpoint x y)
    (before : ¬ Tx.nicOffline KernelLinkMap.pinned x → Template x.cpu.external)
    (up : ¬ Tx.nicOffline KernelLinkMap.pinned y) : Template y.cpu.external :=
  (before (h.online up)).frame h.filter

omit [Kernel.Proofs.NetworkConfig] in
theorem ParkSlot.refl (i : Fin 16) (x : PlatformState) : ParkSlot i x x :=
  ⟨rfl,.refl _⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ParkSlot.trans (a : ParkSlot i x y) (c : ParkSlot i y z) : ParkSlot i x z :=
  ⟨c.state.trans a.state,a.saved.trans c.saved⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ParkSlot.held (f : Frame (HeldBytes i) x.cpu.external y.cpu.external) : ParkSlot i x y :=
  ⟨f.load (n := 32) ((ParkedBytes.state i).mono fun _ hp => HeldBytes.ofParked hp),held_words f⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ParkSlot.afterWake {r : Addr}
    (fr : Frame Inputs (wakeRam x.cpu.external v r) y.cpu.external)
    (still : stateWord y.cpu.external i = 2) : ParkSlot i x y := by
  have ne : i ≠ v := by
    rintro rfl
    exact absurd (still.symm.trans (ParkWake.run fr)) (by decide)
  exact .held ((wake_outside fr).mono fun _ hp => WakeOutside.held ne hp)

omit [Kernel.Proofs.NetworkConfig] in
theorem ParkEndpoint.guarded (path : Span e sig (GuardedCpu w e sig) k x l y)
    (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma)
    (fr : Frame (Window 0x62a9c0 22) x.cpu.external y.cpu.external)
    (dead : DormantFds x.cpu.external → DormantFds y.cpu.external) :
    ParkEndpoint x y :=
  ⟨fr,fun up off => up (GuardedCpu.offlineSpan path dma off),dead⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem parkFilterScan (hp : Window 0x62a9c0 22 p) : ScanLog.kept p := by
  right
  unfold Window at hp
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem ParkSlot.scan (fr : Frame ScanLog.kept x.cpu.external y.cpu.external) (i : Fin 16) :
    ParkSlot i x y := by
  refine ⟨(SlotModel.Kill.role_words (fr.mono fun _ hp => ScanLog.guardBytes (.inr hp)) i).1,?_⟩
  apply fr.mono
  intro p hp
  right
  unfold SavedFrame Window at hp
  rw [procTF_nat] at hp
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem ParkEndpoint.ofScan (path : Span e sig (GuardedCpu w e sig) k x l y)
    (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma)
    (fr : Frame ScanLog.kept x.cpu.external y.cpu.external) :
    ParkEndpoint x y ∧ ∀ i, ParkSlot i x y := by
  refine ⟨.guarded path dma (fr.mono fun _ hp => parkFilterScan hp) ?_,fun i => .scan fr i⟩
  intro dead
  exact dead.frame (fr.mono fun _ hp => ScanLog.guardBytes (.inr hp))
    (fun i => fr.mono fun _ hp => .inl (.inr (.inl ⟨i,hp⟩)))

theorem ParkEndpoint.scan (hw : valid w) (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma)
    (path : Span e sig (ParkScanTick w e sig dest) k x l y) :
    ParkEndpoint x y ∧ ∀ i, ParkSlot i x y :=
  ParkEndpoint.ofScan (path.map fun _ _ _ _ _ s => (parkScanChecks (b := x) hw s.root).2) dma
    (path.fold (fun _ a => Frame ScanLog.kept x.cpu.external a.cpu.external) (.refl _)
      fun _ _ _ _ prev _ s => prev.trans (s.frame hw))

theorem ParkEndpoint.kernel (hw : valid w) (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma)
    (path : Span e sig (ScanLog.KernelTick ScanLog.kept w e sig) k x l y) :
    ParkEndpoint x y ∧ ∀ i, ParkSlot i x y :=
  ParkEndpoint.ofScan (path.map fun _ _ _ _ _ s => (s.checks (b := x) hw).2) dma
    (path.fold (fun _ a => Frame ScanLog.kept x.cpu.external a.cpu.external) (.refl _)
      fun _ _ _ _ prev _ s => prev.trans s.frame)

omit [Kernel.Proofs.NetworkConfig] in
theorem parkFilterChange (v : Fin 16) (hp : Window 0x62a9c0 22 p) : ChangeBytes v p := by
  refine ⟨ScanLog.input (parkFilterScan hp),?_,?_,?_,?_⟩
  all_goals unfold Window at hp
  · unfold Window; omega
  · unfold Window; omega
  · unfold Window; omega
  unfold FxState.Save.region Window
  rw [FxState.slot_nat]
  omega

theorem ParkEndpoint.installLogged (hw : valid w) (env : EnvValid c6iMetalLayout e)
    (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma)
    (path : Span e sig (Schedule.Logged e sig (ChangeDetail w e sig v)) k x l y)
    (fr : Frame (ChangeBytes v) x.cpu.external y.cpu.external) :
    ParkEndpoint x y ∧ ∀ i, ParkSlot i x y := by
  have cpu := path.map (Q := GuardedCpu w e sig)
    fun _ _ _ _ _ s => GuardedCpu.recordedChange hw env s
  refine ⟨.guarded cpu dma (fr.mono fun _ hp => parkFilterChange v hp) ?_,
    fun i => .held (fr.mono fun _ hp => ChangeBytes.held v hp)⟩
  intro dead
  refine path.fold (fun _ a => DormantFds a.cpu.external) dead ?_
  intro _ _ _ _ prior _ step
  exact prior.frame step.1.2.roles (fun i => step.1.2.files.mono fun _ hp => .inl ⟨i,hp⟩)

theorem ParkEndpoint.install (hw : valid w) (env : EnvValid c6iMetalLayout e)
    (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma)
    (path : Span e sig (ParkInstallTick e sig (ChangeDetail w e sig v)) k x l y)
    (fr : Frame (ChangeBytes v) x.cpu.external y.cpu.external) :
    ParkEndpoint x y ∧ ∀ i, ParkSlot i x y :=
  ParkEndpoint.installLogged hw env dma (ParkInstallTick.log path) fr

omit [Kernel.Proofs.NetworkConfig] in
theorem parkFilterWake (v : Fin 16) (hp : Window 0x62a9c0 22 p) : WakeOutside v p := by
  refine ⟨ScanLog.input (parkFilterScan hp),?_⟩
  have := rax_nat v
  have := ProcessRun.field_nat v (off := 688) (by decide)
  unfold Window at hp ⊢
  omega

theorem ParkWakeTick.dormant (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (s : ParkWakeTick v w e sig k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k))
    (before : DormantFds (traceWith e sig b k).cpu.external) :
    DormantFds (traceWith e sig b (k+1)).cpu.external := by
  have fds (i : Fin 16) : Frame (fdBytes i)
      (traceWith e sig b k).cpu.external (traceWith e sig b (k+1)).cpu.external :=
    s.step.2.2.2.2.1.mono fun _ hp => .inl ⟨i,hp⟩
  rcases s.roleStore hb edge with roles | ⟨_,store⟩
  · exact before.frame roles fds
  have run : SlotModel.Kill.stateWord (traceWith e sig b (k+1)).cpu.external v = 1 :=
    (ProcessRun.field_load _ v (off := 688) (by decide)).trans
      (congrArg UInt32.toBitVec (ProcessRun.ProcStore.dword (d := 1) store (by decide) (by decide)))
  intro i dead d
  have ne : i ≠ v := by
    rintro rfl
    rw [run] at dead
    exact (by decide : ¬ ((1 : BitVec 32) = 0 ∨ (1 : BitVec 32) = 3)) dead
  have same : SlotModel.Kill.stateWord (traceWith e sig b (k+1)).cpu.external i =
      SlotModel.Kill.stateWord (traceWith e sig b k).cpu.external i :=
    (ParkWake.other s.outside ne).state
  rw [same] at dead
  rw [← FsRecovery.entry_number,same_entry (fds i) d,FsRecovery.entry_number]
  exact before i dead d

theorem ParkEndpoint.advance (hb : Booted pin w e b) (act : traceWith e sig b k = x)
    (cov : CoveredPrefix e sig b k) (path : Span e sig (ParkAdvanceTick v w e sig) k x l y) :
    ParkEndpoint x y ∧ ∀ i, i ≠ v → ParkSlot i x y := by
  let I : Resume.Post := fun t a =>
    CoveredPrefix e sig b t ∧ traceWith e sig b t = a ∧
    ParkEndpoint x a ∧ ∀ i, i ≠ v → ParkSlot i x a
  suffices I l y from this.2.2
  refine path.fold I ⟨cov,act,.refl _,fun i _ => .refl i _⟩ ?_
  rintro t a c o ⟨cv,atA,prev,keep⟩ edge step
  obtain ⟨next,atC,obs⟩ := edge.actual atA cv
  refine ⟨next,atC,?_⟩
  subst a c o
  have dma := (DmaRun.config hb sig t).1
  change (raiseSignal (sig t) (traceWith e sig b t)).nic.cfg.dma = c6iMetalLayout.nicDma at dma
  rw [(raised_fields _ _).1] at dma
  rcases step with ⟨dest,s⟩ | s
  · obtain ⟨ep,slots⟩ := ParkEndpoint.scan hb.1 dma (.snoc (.zero _ _) edge s)
    exact ⟨prev.trans ep,fun i ne => (keep i ne).trans (slots i)⟩
  have cpu := (s.checks (b := b) hb.1).2
  refine ⟨prev.trans ⟨s.outside.mono (fun _ hp => parkFilterWake v hp),
    fun up off => up (cpu.offline edge dma off),s.dormant hb edge⟩,?_⟩
  intro i ne
  exact (keep i ne).trans (.held (s.outside.mono fun _ hp => WakeOutside.held ne hp))

end Kernel.Proofs.Direct.RunGuardCold
