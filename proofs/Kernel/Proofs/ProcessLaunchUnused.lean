import Kernel.Proofs.ProcessLaunch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessLaunch

open Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.Guarantees
set_option autoImplicit false

theorem unused {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {k : Nat} (boot : Booted pin w e b) (first : FirstUser (traceWith e sig b) k)
    (i : ProcessView.Slot) (hi : 3 ≤ i.val) :
    Transport.procField ProcessView.link (traceWith e sig b k) i ProcessView.link.procNetCapOff = 0 := by
  obtain ⟨_,done,same⟩ := chosen boot first
  rw [same k (Nat.le_refl k)]
  exact done.2.first.unused.net i hi

end Kernel.Proofs.Direct.ProcessLaunch
