import Kernel.Proofs.DmaRunPollMarker
import Kernel.Proofs.DmaRunDoorView

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
openEnaInternals

variable {cfg : Ena.Config} {m : Ram} {d z : Ena.Device}
  {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b x y : PlatformState}
  {k : Nat} {cpu : BusCpu} {o : StepObs}

omit [Kernel.Proofs.NetworkConfig] in
theorem acq_service (dma : cfg.dma = c6iMetalLayout.nicDma) (i : Ena.Input)
    (f : Option ByteArray) (door : Doors cfg d m z)
    (safe : ∀ u ∈ barEvents cfg m, u.offset ≠ Reg.devCtl)
    (targets : ServiceTargets cfg d m i) :
    let io := applyBar0Writes cfg d m i
    let out := Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg io.nic io.ram f i
    AcqStep z m out.nic out.ram := by
  have view := congrArg adminView door
  exact AcqStep.captured dma i f view safe targets

theorem acq_at (hb : Booted pin w e b) (step : BusStep e (steppedWith e sig b k) cpu)
    (door : Doors (traceWith e sig b k).nic.cfg (traceWith e sig b k).nic.dev cpu.external.ram d)
    (safe : ∀ u ∈ barEvents (traceWith e sig b k).nic.cfg cpu.external.ram, u.offset ≠ Reg.devCtl)
    (targets : let a := steppedWith e sig b k
               ServiceTargets a.nic.cfg a.nic.dev cpu.external.ram (e.nicInput a.stepNum)) :
    AcqStep d cpu.external.ram (traceWith e sig b (k+1)).nic.dev
      (traceWith e sig b (k+1)).cpu.external := by
  let a := steppedWith e sig b k
  have eq : a.nic = (traceWith e sig b k).nic := (raised_fields _ _).1
  have ev : Doors a.nic.cfg a.nic.dev cpu.external.ram d := by rw [eq]; exact door
  rw [(next_trace (b₀ := b) (sig := sig) (k := k) step.retire).1]
  exact acq_service (config hb sig k).1 (e.nicInput a.stepNum) (e.rxFrames a.stepNum) ev
    (by rw [eq]; exact safe) targets

theorem acq_data (hb : Booted pin w e b) (step : BusStep e (steppedWith e sig b k) cpu)
    (events : ∀ x ∈ (obsWith e sig b k).mmioWrites, DataDoor x)
    (targets : let a := steppedWith e sig b k
               ServiceTargets a.nic.cfg a.nic.dev cpu.external.ram (e.nicInput a.stepNum)) :
    AcqStep (traceWith e sig b k).nic.dev cpu.external.ram (traceWith e sig b (k+1)).nic.dev
      (traceWith e sig b (k+1)).cpu.external := by
  rw [events_at step] at events
  refine acq_at hb step (.data _ events) ?_ targets
  intro u hu
  rcases events u hu with h | h <;> rw [h] <;> decide

omit [Kernel.Proofs.NetworkConfig] in
theorem inputs_edge (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma) (edge : Edge e sig k x y o)
    (ret : retiredMemory e (raiseSignal (sig k) x) = some m)
    (targets : ServiceTargets x.nic.cfg x.nic.dev m (e.nicInput x.stepNum)) :
    Frame InputByte m y.cpu.external := by
  obtain ⟨t,step,rfl,rfl⟩ := retired_iff.mp edge
  let a := raiseSignal (sig k) x
  have eq : a.nic = x.nic := (raised_fields _ _).1
  rw [← Option.some.inj (step.ram.symm.trans ret)] at targets ⊢
  have actual : ServiceTargets a.nic.cfg a.nic.dev t.external.ram (e.nicInput a.stepNum) := by
    rw [eq,show a.stepNum = x.stepNum from (raised_fields _ _).2.2.1]
    exact targets
  exact (service_inputs (by rw [eq,dma]) actual (e.rxFrames a.stepNum)).2

end Kernel.Proofs.Direct.DmaRun
