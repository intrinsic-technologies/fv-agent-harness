import Kernel.Proofs.ConsoleRunStaging
import Kernel.Proofs.NmiTracked

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c a y : PlatformState} {i j : Nat} {o : StepObs} {R : Check}

theorem BootPair.ReplayCheck.uniform (h : BootPair.ReplayCheck w e a)
    (he : EnvValid c6iMetalLayout e) : ∃ t, InterruptReplay.Uniform e a t := by
  cases h with
  | issue proof =>
    obtain ⟨t,step⟩ := proof.success
    refine ⟨t,step,?_⟩
    intro m status P sep same
    obtain ⟨u,v,actual,next,related⟩ := proof.again status (fun p hp => sep p (.inl hp)) same
    have eq := RunSecurity.bus_unique actual step
    subst u
    exact ⟨v,next,related⟩
  | enter bd ctx pending => exact ⟨_,Nmi.uniform_enter bd ctx pending⟩
  | leave paused => exact ⟨_,Nmi.uniform_leave paused he⟩

theorem Nmi.Tracked.staging (h : Nmi.Tracked w e sig i a y o) (hw : valid w)
    (he : EnvValid c6iMetalLayout e) (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma)
    (bar : a.nic.cfg.mmioBase = w.nicMmioBase) (edge : Edge e sig i a y o) :
    Console.StagingStep e (raiseSignal (sig i) a) y o := by
  obtain ⟨_,issue⟩ := h.replay.uniform he
  have nic := (raised_fields (sig i) a).1
  exact Console.StagingStep.ofUniform hw (by rw [nic,dma]) (by rw [nic,bar]) issue edge

omit [Kernel.Proofs.NetworkConfig] in
theorem KeyHandoff.stagingSpan (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma)
    (bar : a.nic.cfg.mmioBase = w.nicMmioBase) (path : Span e sig R i a j y)
    (step : ∀ {k x z out}, R k x z out → x.nic.cfg.dma = c6iMetalLayout.nicDma →
      x.nic.cfg.mmioBase = w.nicMmioBase → Edge e sig k x z out →
      Console.StagingStep e (raiseSignal (sig k) x) z out) :
    Span e sig (fun k x z out => Console.StagingStep e (raiseSignal (sig k) x) z out)
      i a j y := by
  refine (path.fold (fun k x => x.nic.cfg = a.nic.cfg ∧
    Span e sig (fun l u v obs => Console.StagingStep e (raiseSignal (sig l) u) v obs)
      i a k x) ⟨rfl,.zero _ _⟩ ?_).2
  rintro k x z out ⟨cfg,past⟩ edge proof
  exact ⟨edge.timing.2.2.1.trans cfg,
    past.snoc edge (step proof (by rw [cfg,dma]) (by rw [cfg,bar]) edge)⟩

end Kernel.Proofs.Direct
