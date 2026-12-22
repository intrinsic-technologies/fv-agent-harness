import Kernel.Proofs.DmaRunWaitingSafe
import Kernel.Proofs.RunServiceRingRule
import Kernel.Proofs.RunIngressCoverage

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open DmaRun (Muted UserReady Waiting ServiceTargets user_targets)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k j : Nat} {o : StepObs} {P : Check}

theorem Unused.serviceAt (a : Unused e sig b k x)
    (edge : Edge e sig k x y o) (quiet : o.mmioWrites = []) :
    RunIngress.ServiceAt e (raiseSignal (sig k) x) := by
  obtain ⟨t,bus,rfl,rfl⟩ := retired_iff.mp edge
  change barEvents (raiseSignal (sig k) x).nic.cfg t.external.ram = [] at quiet
  rw [(raised_fields _ _).1] at quiet
  let i := e.nicInput x.stepNum
  have hw : UserReady x.nic.cfg x.nic.dev t.external.ram := by
    rcases a.cold with cold | cold <;> rw [cold] <;>
      exact .empty (.empty rfl rfl rfl rfl) rfl rfl rfl rfl
  have muted : Muted x.nic.dev := by
    rcases a.cold with cold | cold <;> rw [cold] <;> exact .inr ⟨rfl,rfl,rfl⟩
  have wait : Waiting x.nic.cfg x.nic.dev t.external.ram := by
    intro tail hit
    rw [a.device.admin] at hit
    contradiction
  have targets := user_targets i a.dma quiet a.device.read muted wait hw
  refine RunIngress.ServiceAt.of_raised bus targets ?_ (.quiet quiet (wait.safe a.dma))
  refine RunIngress.ServiceInputs.quiet targets quiet hw.admin ?_
  have pre := (a.tx.idle.prepare (cfg := x.nic.cfg) (m := t.external.ram) i
    (by simp [quiet])).1
  exact fun _ => .idle pre.1 pre.2.1

theorem Unused.stepTargets (a : Unused e sig b k x)
    (edge : Edge e sig k x y o) (quiet : o.mmioWrites = []) :
    ∀ {t}, BusStep e (raiseSignal (sig k) x) t →
      ServiceTargets (raiseSignal (sig k) x).nic.cfg (raiseSignal (sig k) x).nic.dev
        t.external.ram (e.nicInput (raiseSignal (sig k) x).stepNum) := by
  intro t bus
  exact (a.serviceAt edge quiet).targets bus

variable [Kernel.Proofs.NetworkConfig]

theorem Unused.cover (a : Unused e sig b k x) (hb : Booted pin w e b)
    (path : Span e sig P k x j y)
    (quiet : ∀ {l u z obs}, P l u z obs → obs.mmioWrites = []) :
    Span e sig (RunIngress.BootCheck e sig) k x j y := by
  have out := path.fold (fun l u => Unused e sig b l u ∧
      Span e sig (RunIngress.BootCheck e sig) k x l u) ⟨a,.zero _ _⟩ (by
    rintro _ _ _ _ ⟨prev,steps⟩ edge h
    exact ⟨prev.edge hb edge (quiet h),steps.snoc edge (prev.serviceAt edge (quiet h)).toBoot⟩)
  exact out.2

end Kernel.Proofs.Direct.RunService
