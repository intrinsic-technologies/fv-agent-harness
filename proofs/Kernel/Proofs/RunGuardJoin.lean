import Kernel.Proofs.BootContinuationRamfs
import Kernel.Proofs.IngressRunResponse
import Kernel.Proofs.RunGuardCold
import Kernel.Proofs.ColdGuardRng
import Kernel.Proofs.RunMacBar
import Kernel.Proofs.ColdGuardRngDevice

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {l i j : Nat}

structure Response (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Nat) (a : PlatformState) (j : Nat) (c : PlatformState) : Prop where
  mac : RunMac.Cursor w e sig b j c
  ingress : RunIngress.InitSpan w e sig b i a j c
  boot : BootPair.Response w e sig b i a j c
  timed : ∃ k, 62 ≤ k ∧ k+10+Direct.Paging.cost ≤ i ∧ ColdGuard.Session e sig b k c.cpu.external ∧
    ∃ r d, Span e sig (NicExec.Guarded w e sig) i a r d ∧
      NicExec.BeforeBar w e a d ∧ Span e sig (NicBar.Checked w e sig) r d j c ∧
      ∀ t, r ≤ t → t ≤ j → ColdGuard.Session e sig b k (traceWith e sig b t).cpu.external

end Kernel.Proofs.Direct.RunGuardCold
