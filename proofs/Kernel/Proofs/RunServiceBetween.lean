import Kernel.Proofs.RunServiceHandoff
import Kernel.Proofs.RunServiceKernel
import Kernel.Proofs.RunServiceKernelCheck
import Kernel.Proofs.DmaRunQuietIo
import Kernel.Proofs.DmaRunBefore
import Kernel.Proofs.UserRunBind

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions RunSecurity
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure Between (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (h k : Nat) (x : PlatformState) : Prop extends Resident e sig b h k x where
  idle : DmaRun.Idle (traceWith e sig b) (obsWith e sig b) k
  tail : x.nic.dev.ctrl.txTail = none
  pending : x.nic.dev.ctrl.txPending = []

structure Runtime (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (h k : Nat) (x : PlatformState) : Prop extends Resident e sig b h k x where
  history : DmaRun.History (traceWith e sig b) (obsWith e sig b) k
  head : 11 ≤ x.nic.dev.adminHead

variable {I : Invariant} {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld}
  {b x y : PlatformState} {k j h : Nat} {o : StepObs} {i : Fin 16} {t : BusCpu}
  {K : Check} {Q : View → Prop}

theorem Between.first (a : Initialized e sig b k x)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) k) (words : Counters x.cpu.external 0) :
    Between e sig b 0 k x ∧ EgressRun.UserDebt w (traceWith e sig b) (obsWith e sig b) k x := by
  obtain ⟨owner,idle,debt⟩ := a.first (w := w) first words
  exact ⟨⟨owner,idle,a.tx.idle.1,a.tx.idle.2.1⟩,debt⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Between.runtime (a : Between e sig b h k x) : Runtime e sig b h k x :=
  ⟨a.toResident,a.idle.history,by rw [← a.actual]; exact a.idle.head⟩

theorem Between.debt (a : Between e sig b h k x) :
    EgressRun.UserDebt w (traceWith e sig b) (obsWith e sig b) k x :=
  .idle a.tail a.pending

structure QuietDevice (d : Ena.Device) : Prop extends DmaRun.BootIdle d where
  groups : d.ctrl.groups = 0

omit [Kernel.Proofs.NetworkConfig] in
theorem Between.device (a : Between e sig b h k x) : QuietDevice x.nic.dev := by
  refine ⟨⟨?_,?_,a.tail,a.pending⟩,?_⟩
  · rw [← a.actual]
    exact a.idle.history.read
  · rw [← a.actual]
    exact a.idle.empty
  · rw [← a.actual]
    exact a.idle.history.groups

omit [Kernel.Proofs.NetworkConfig] in
theorem QuietDevice.edge (a : QuietDevice x.nic.dev)
    (_dma : x.nic.cfg.dma = c6iMetalLayout.nicDma)
    (edge : Edge e sig k x y o) (empty : o.mmioWrites = []) : QuietDevice y.nic.dev := by
  obtain ⟨t,_,rfl,rfl⟩ := retired_iff.mp edge
  let u := raiseSignal (sig k) x
  let input := e.nicInput u.stepNum
  let io := applyBar0Writes u.nic.cfg u.nic.dev t.external.ram input
  have same : u.nic = x.nic := (raised_fields _ _).1
  have pre : QuietDevice u.nic.dev := by rw [same]; exact a
  obtain ⟨still,d,kind,kept⟩ :=
    DmaRun.quiet_io u.nic.cfg u.nic.dev t.external.ram input empty (.inl pre.groups) pre.toBootIdle
  have async := DmaRun.async_frame u.nic.cfg io.nic io.ram (e.rxFrames u.stepNum) input
  refine ⟨still.frame async,?_⟩
  have groups : d.ctrl.groups = 0 := by
    rcases kind with rfl | ⟨up,_,rfl⟩ <;> exact pre.groups
  exact (congrArg (fun v => v.ctrl.groups) (kept.trans async).same).trans groups

omit [Kernel.Proofs.NetworkConfig] in
theorem QuietDevice.through (a : QuietDevice x.nic.dev)
    (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma) (path : Span e sig K k x j y)
    (quiet : ∀ {l c d obs}, K l c d obs → obs.mmioWrites = []) : QuietDevice y.nic.dev := by
  have all := path.fold (fun _ z => z.nic.cfg.dma = c6iMetalLayout.nicDma ∧ QuietDevice z.nic.dev)
    ⟨dma,a⟩ fun _ _ _ _ pre edge chk =>
      ⟨by rw [edge.timing.2.2.1,pre.1],pre.2.edge pre.1 edge (quiet chk)⟩
  exact all.2

theorem Between.through (a : Between e sig b h k x)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b k)
    (path : Span e sig K k x j y)
    (checked : ∀ {l c d obs}, K l c d obs →
      c.cpu.CPL = 0 ∧ NoDoorbell e sig l c d obs)
    (frame : Frame CounterBytes x.cpu.external y.cpu.external)
    (down : Tx.nicOffline KernelLinkMap.pinned x → Tx.nicOffline KernelLinkMap.pinned y) :
    Between e sig b h j y := by
  have owner := a.toResident.through (path.map fun _ _ _ _ _ hit => (checked hit).2.1) frame down
  have q := a.device.through a.dma path fun hit => (checked hit).2.2
  have data : Span e sig DmaRun.KernelData k x j y := by
    apply path.map
    intro _ _ _ _ _ hit
    refine ⟨(checked hit).1,?_⟩
    rw [(checked hit).2.2]
    intro _ mem
    contradiction
  exact ⟨owner,(a.idle.through hb a.actual cov data).1,q.tail,q.pending⟩

theorem Runtime.through (a : Runtime e sig b h k x)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b k)
    (path : Span e sig K k x j y)
    (checked : ∀ {l c d obs}, K l c d obs →
      DmaRun.Protected e sig l c d obs ∧ Preserves e sig l c d obs)
    (frame : Frame CounterBytes x.cpu.external y.cpu.external)
    (down : Tx.nicOffline KernelLinkMap.pinned x → Tx.nicOffline KernelLinkMap.pinned y) :
    Runtime e sig b h j y := by
  have owner := a.toResident.through (path.map fun _ _ _ _ _ hit => (checked hit).2) frame down
  obtain ⟨_,rx⟩ := a.toResident.receiver
  have checks := rx.kernelChecks path (fun hit => (checked hit).2)
  have next := a.history.through hb a.actual cov a.head
    (checks.map fun _ _ _ _ _ hit => ⟨(checked hit.1).1,hit.2⟩)
  exact ⟨owner,next.1,Nat.le_trans a.head next.2⟩

end Kernel.Proofs.Direct.RunService
