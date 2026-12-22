import Kernel.Proofs.AssemblyBootService
import Kernel.Proofs.AssemblyQueueCommand
import Kernel.Proofs.NicBarLinkPass

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.EgressRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {i j : Nat} {K : Check}

theorem BootCq.along (src : BootCq e sig b i x) (hb : Booted pin w e b)
    (quiet : Span e sig QuietTx i x j y)
    (path : Span e sig K i x j y)
    (cpu : ∀ {k a c o}, K k a c o → CqCpu e sig k a) : BootCq e sig b j y := by
  have ticks := (path.traced src.tx.state src.tx.cover).2.2
  have advance : ∀ {l z}, Span e sig QuietTx i x l z → l ≤ j → BootCq e sig b l z := by
    intro l z segment
    induction segment with
    | zero => exact fun _ => src
    | @snoc k a c o earlier edge silent ih =>
      intro le
      have low := earlier.fold (fun t _ => i ≤ t) (Nat.le_refl i)
        (fun _ _ _ _ old _ _ => Nat.le.step old)
      have pre := ih (by omega)
      apply pre.edge hb edge silent
      have mem := cpu (ticks k low le)
      rw [pre.tx.state] at mem
      exact mem
  exact advance quiet (Nat.le_refl j)

private theorem scanQuiet (scan : NicBar.LinkPoll.Pass w e sig b i x j y) :
    Span e sig QuietTx i x j y := by
  apply scan.writes.map
  intro _ _ _ o _ hit
  unfold QuietTx Tx.txDoorbellWrites
  rcases hit with quiet | ⟨v,sent⟩
  · rw [quiet]; rfl
  · rw [sent]; rfl

theorem BootCq.pass (src : BootCq e sig b i x) (hb : Booted pin w e b)
    (scan : NicBar.LinkPoll.Pass w e sig b i x j y)
    (path : Span e sig (fun t a c o =>
      RunService.Preserves e sig t a c o ∧ CqCpu e sig t a) i x j y) :
    BootCq e sig b j y := by
  exact src.along hb (scanQuiet scan) path (fun s => s.2)

theorem BootCq.scanInputs (src : BootCq e sig b i x) (hb : Booted pin w e b)
    (rx : RunService.Active e sig b 0 [] i x)
    (scan : NicBar.LinkPoll.Pass w e sig b i x j y)
    (path : Span e sig (fun t a c o =>
      RunService.Preserves e sig t a c o ∧ CqCpu e sig t a) i x j y) :
    Span e sig (RunIngress.BootCheck e sig) i x j y :=
  rx.bootSpan hb src.tx (path.map fun _ _ _ _ _ s => s.1) (scanQuiet scan)

end Kernel.Proofs.Direct.EgressRun
