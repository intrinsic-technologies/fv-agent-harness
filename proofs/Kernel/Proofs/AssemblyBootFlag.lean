import Kernel.Proofs.AssemblyBootService
import Kernel.Proofs.NicExecFlagPlan
import Kernel.Proofs.RunServiceRuntime

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open RunIngress (BootCheck)
open EgressRun (BeforeTx QuietTx)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {h i j : Nat} {o : StepObs} {pc : Addr}
  {v : BitVec 32} {live : List RxCompletion} {P : Check}

theorem Active.bootAlong (a : Active e sig b h live i x) (hb : Booted pin w e b)
    (tx : BeforeTx e sig b i x) (path : Span e sig P i x j y)
    (check : ∀ {l} {u z : PlatformState} {obs}, u.nic.cfg.dma = c6iMetalLayout.nicDma →
      P l u z obs → Preserves e sig l u z obs ∧ QuietTx l u z obs) :
    Span e sig (BootCheck e sig) i x j y := by
  have both := path.fold (fun k z => z.nic.cfg.dma = c6iMetalLayout.nicDma ∧
      Span e sig (Preserves e sig) i x k z ∧ Span e sig QuietTx i x k z)
    ⟨a.scheduled.dma,.zero _ _,.zero _ _⟩ fun _ _ _ _ pre edge s =>
      ⟨by rw [edge.timing.2.2.1,pre.1],pre.2.1.snoc edge (check pre.1 s).1,
        pre.2.2.snoc edge (check pre.1 s).2⟩
  exact a.bootSpan hb tx both.2.1 both.2.2

theorem Preserves.statusWrite (s : NicExec.FlagStep w e sig pc v i x y o)
    (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma) : Preserves e sig i x y o := by
  have silent := s.tracked.quiet.2.2
  rcases s with irq | wr
  · exact .quiet irq.quiet dma
  have frame := NicExec.flagKeep x.cpu.external v
  refine .ofFrame silent wr.retired (frame.mono ?_) (frame.mono ?_) (fun _ => frame.mono ?_)
  · intro p hp
    unfold RxRegion at hp
    unfold Window
    omega
  · intro p hp
    unfold NicBar.ConfigBytes Window at hp
    unfold Window
    omega
  · intro p hp
    unfold AqRegion at hp
    unfold Window
    omega

theorem Active.bootFlag (a : Active e sig b h live i x) (hb : Booted pin w e b)
    (tx : BeforeTx e sig b i x) (path : Span e sig (NicExec.FlagStep w e sig pc v) i x j y) :
    Span e sig (BootCheck e sig) i x j y :=
  a.bootAlong hb tx path fun dma s => ⟨.statusWrite s dma,s.noTx⟩

end Kernel.Proofs.Direct.RunService
