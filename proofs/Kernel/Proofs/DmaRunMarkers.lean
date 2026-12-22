import Kernel.Proofs.DmaRunPollService

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NicAdmin (slot)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {m n : Ram} {h : Nat} {w : InitialWorld} {e : PlatformEnv}
  {sig : SignalSchedule} {b x y : PlatformState} {k : Nat} {o : StepObs} {cpu : BusCpu}

structure Markers (m : Ram) : Prop where
  sq : Marker 11 m
  cq : Marker 12 m

omit [Kernel.Proofs.NetworkConfig] in
theorem acq_dma (p : Addr) (hp : AcqArea p) : c6iMetalLayout.nicDma.contains p := by
  change 0x1602000 ≤ p.toNat ∧ p.toNat < 0x1602800 at hp
  change 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Markers.frame (markers : Markers m) (fr : Frame AcqArea m n) : Markers n :=
  ⟨markers.sq.frame fr,markers.cq.frame fr⟩

theorem Markers.step (markers : Markers (traceWith e sig b k).cpu.external)
    (hb : Booted pin w e b) (step : BusStep e (steppedWith e sig b k) cpu)
    (empty : (traceWith e sig b k).nic.dev.ctrl.adminTail = none)
    (events : ∀ x ∈ (obsWith e sig b k).mmioWrites, DataDoor x)
    (fr : Frame c6iMetalLayout.nicDma.contains (traceWith e sig b k).cpu.external cpu.external.ram)
    (targets : let a := steppedWith e sig b k
               ServiceTargets a.nic.cfg a.nic.dev cpu.external.ram (e.nicInput a.stepNum)) :
    Markers (traceWith e sig b (k+1)).cpu.external :=
  markers.frame ((fr.mono acq_dma).trans ((acq_data hb step events targets).idle empty).2)

omit [Kernel.Proofs.NetworkConfig] in
theorem acq_edge (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma)
    (edge : Edge e sig k x y o) (ret : retiredMemory e (raiseSignal (sig k) x) = some m)
    (events : ∀ a ∈ o.mmioWrites, DataDoor a)
    (targets : ServiceTargets x.nic.cfg x.nic.dev m (e.nicInput x.stepNum)) :
    AcqStep x.nic.dev m y.nic.dev y.cpu.external := by
  obtain ⟨t,step,rfl,rfl⟩ := retired_iff.mp edge
  let a := raiseSignal (sig k) x
  have eq : a.nic = x.nic := (raised_fields _ _).1
  rw [← Option.some.inj (step.ram.symm.trans ret)] at targets ⊢
  rw [← eq]
  have pin' : a.nic.cfg.dma = c6iMetalLayout.nicDma := by rw [eq,dma]
  have ev : ∀ u ∈ barEvents a.nic.cfg t.external.ram, DataDoor u := events
  refine acq_service pin' (e.nicInput a.stepNum) (e.rxFrames a.stepNum) (.data a.nic.dev ev) ?_ ?_
  · intro u hu
    rcases ev u hu with h | h <;> rw [h] <;> decide
  · rw [eq,show a.stepNum = x.stepNum from (raised_fields _ _).2.2.1]
    exact targets

end Kernel.Proofs.Direct.DmaRun
