import Kernel.Proofs.DmaRunMarkers
import Kernel.Proofs.RunServiceBetween

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure AcqSafe (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (x _y : PlatformState) (o : StepObs) : Prop where
  events : ∀ a ∈ o.mmioWrites, DmaRun.DataDoor a
  cpu : ∃ m, retiredMemory e (raiseSignal (sig k) x) = some m ∧
    Frame DmaRun.AcqArea x.cpu.external m

variable {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld}
  {x y b : PlatformState} {k j h : Nat} {o : StepObs} {K : Check}
  {live : List RxCompletion} {c : RxCompletion}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop} {next : Addr} {off : Nat} {src : BitVec 3}

omit [Kernel.Proofs.NetworkConfig] in
theorem CpuDma.acq (a : CpuDma e sig k x) (empty : o.mmioWrites = []) :
    AcqSafe e sig k x y o := by
  obtain ⟨m,ret,fr⟩ := a
  refine ⟨?_,m,ret,fr.mono DmaRun.acq_dma⟩
  rw [empty]
  intro _ mem
  contradiction

theorem CpuDma.replayed (irq : Replayed w e sig k x y o) : CpuDma e sig k x :=
  irq.dma

theorem AcqSafe.trace (a : SlotModel.HighCert.Trace D J w e sig k x y o)
    (miss : ∀ p v, J p v → ¬ DmaRun.AcqArea p) : AcqSafe e sig k x y o := by
  refine ⟨?_,cpu_frame a.replays ?_⟩
  · rw [a.quiet.1.2.2]
    intro _ mem
    contradiction
  · intro p v found hp
    have log : HighCopy.Logged J (storesAt e (raiseSignal (sig k) x)) := fun _ _ => a.journal
    have high : HighCert.Dma p := by
      change 0x1602000 ≤ p.toNat ∧ p.toNat < 0x1602800 at hp
      unfold HighCert.Dma
      omega
    exact miss p v (log.dma found high) hp

theorem AcqSafe.inputs (a : SlotModel.HighCert.Trace D J w e sig k x y o)
    (input : ∀ p v, J p v → DmaRun.InputByte p) : AcqSafe e sig k x y o := by
  refine .trace a ?_
  intro p v store hp
  have range := input p v store
  unfold DmaRun.InputByte at range
  change 0x1602000 ≤ p.toNat ∧ p.toNat < 0x1602800 at hp
  omega

abbrev CheckedAcq (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k x y o => AcqSafe e sig k x y o ∧ ∀ {t}, BusStep e (raiseSignal (sig k) x) t →
    DmaRun.ServiceTargets (raiseSignal (sig k) x).nic.cfg (raiseSignal (sig k) x).nic.dev
      t.external.ram (e.nicInput (raiseSignal (sig k) x).stepNum)

omit [Kernel.Proofs.NetworkConfig] in
theorem Active.acqChecks (a : Active e sig b h live k x)
    (path : Span e sig K k x j y)
    (check : ∀ {l u v obs}, K l u v obs → AcqSafe e sig l u v obs ∧ Preserves e sig l u v obs) :
    Span e sig (CheckedAcq e sig) k x j y := by
  have out := path.fold (fun i z => Active e sig b h live i z ∧ Span e sig (CheckedAcq e sig) k x i z)
    ⟨a,.zero _ _⟩ (by
      rintro _ _ _ _ ⟨pre,prior⟩ edge hit
      obtain ⟨acq,safe⟩ := check hit
      exact ⟨(pre.edge edge safe).1,prior.snoc edge ⟨acq,pre.stepTargets edge safe⟩⟩)
  exact out.2

omit [Kernel.Proofs.NetworkConfig] in
theorem AcqSafe.through (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma)
    (empty : x.nic.dev.ctrl.adminTail = none)
    (path : Span e sig (CheckedAcq e sig) k x j y) :
    y.nic.dev.ctrl.adminTail = none ∧ Frame DmaRun.AcqArea x.cpu.external y.cpu.external := by
  have out := path.fold (fun _ z => z.nic.cfg.dma = c6iMetalLayout.nicDma ∧
      z.nic.dev.ctrl.adminTail = none ∧ Frame DmaRun.AcqArea x.cpu.external z.cpu.external)
    ⟨dma,empty,.refl _⟩ (by
      rintro _ _ _ _ ⟨cfg,free,frame⟩ edge ⟨⟨events,m,ret,cpu⟩,targets⟩
      obtain ⟨_,bus,_⟩ := retired_iff.mp edge
      have atBus := targets bus
      rw [(raised_fields _ _).1,(raised_fields _ _).2.2.1,
        Option.some.inj (bus.ram.symm.trans ret)] at atBus
      obtain ⟨same,keep⟩ := (DmaRun.acq_edge cfg edge ret events atBus).idle free
      exact ⟨by rw [edge.timing.2.2.1,cfg],
        (congrArg (fun d => d.ctrl.adminTail) same).trans free,frame.trans (cpu.trans keep)⟩)
  exact out.2

structure Marked (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (h k : Nat) (x : PlatformState) : Prop extends Between e sig b h k x where
  markers : DmaRun.Markers x.cpu.external

omit [Kernel.Proofs.NetworkConfig] in
theorem Marked.keep (a : Marked e sig b h k x)
    (path : Span e sig (CheckedAcq e sig) k x j y) : DmaRun.Markers y.cpu.external :=
  a.markers.frame (AcqSafe.through a.dma a.toBetween.device.admin path).2

end Kernel.Proofs.Direct.RunService
