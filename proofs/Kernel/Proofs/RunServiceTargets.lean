import Kernel.Proofs.RunServiceCapture

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Platform Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {e : PlatformEnv} {sig : SignalSchedule} {b x y : PlatformState}
  {k h : Nat} {live : List RxCompletion} {o : StepObs} {t : BusCpu}

theorem Running.ordinaryOwned (a : Running e sig b k h live x) {m : Ram}
    (mem : Frame RxRegion x.cpu.external m)
    (events : Ordinary (barEvents x.nic.cfg m)) :
    Owned (Origin e sig b k) h live (produced e sig b k) (handled x.nic.cfg x.nic.dev m) := by
  have pre : Owned (Origin e sig b k) h live (produced e sig b k) (beginStep x.nic.cfg x.nic.dev m) :=
    ⟨a.ring.frame mem,a.enabled,a.toScheduled.count⟩
  exact pre.stable (ordinary _ events)

theorem Preserves.eventsAt (a : Preserves e sig k x y o) (edge : Edge e sig k x y o)
    (bus : BusStep e (raiseSignal (sig k) x) t) :
    Ordinary (barEvents x.nic.cfg t.external.ram) := by
  have eq := (PlatformStepResult.next.inj (bus.retire.symm.trans edge)).2
  have safe := a.events
  rw [← eq] at safe
  change Ordinary (barEvents (raiseSignal (sig k) x).nic.cfg t.external.ram) at safe
  rwa [(raised_fields _ _).1] at safe

theorem Active.targets (a : Active e sig b h live k x) (edge : Edge e sig k x y o)
    (bus : BusStep e (raiseSignal (sig k) x) t) (safe : Preserves e sig k x y o) :
    DmaRun.ServiceTargets x.nic.cfg x.nic.dev t.external.ram (e.nicInput x.stepNum) := by
  obtain ⟨_,run⟩ := a
  have owned := run.ordinaryOwned (safe.bus bus) (safe.eventsAt edge bus)
  exact owned.targets run.dma _ (run.capture edge bus safe)

theorem Active.stepTargets (a : Active e sig b h live k x) (edge : Edge e sig k x y o)
    (safe : Preserves e sig k x y o) :
    ∀ {t}, BusStep e (raiseSignal (sig k) x) t →
      DmaRun.ServiceTargets (raiseSignal (sig k) x).nic.cfg (raiseSignal (sig k) x).nic.dev
        t.external.ram (e.nicInput (raiseSignal (sig k) x).stepNum) := by
  intro t bus
  rw [(raised_fields _ _).1,(raised_fields _ _).2.2.1]
  exact a.targets edge bus safe

end Kernel.Proofs.Direct.RunService
