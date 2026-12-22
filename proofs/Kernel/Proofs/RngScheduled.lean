import Kernel.Proofs.NmiTracked
import Kernel.Proofs.RngSecurity

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Rng
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 420000

open Kernel.Spec.Guarantees.Definitions
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {b c : PlatformState} {i j k n : Nat}

structure Checked (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (n : Nat) : Prop extends Security w e sig b n where
  ticks : ∀ k ≤ n, (traceWith e sig b k).stepNum = k ∧
    (traceWith e sig b k).tsc = e.clock.sample k
  interrupt : ∀ k < n, Kernel.Proofs.Checked.NmiDeliveredAt e sig b k →
    CoveredPrefix e sig b (k+2) ∧
    Resume.RoundTrip w e sig k (traceWith e sig b k) (traceWith e sig b (k+1))
      (traceWith e sig b (k+2)) (obsWith e sig b k) (obsWith e sig b (k+1))

theorem checked (hb : Booted pin w e b) (p : Nmi.Path w e sig b n)
    (ip : inText (traceWith e sig b n).cpu.RIP) : Checked w e sig b n :=
  ⟨Security.ofPath hb (Nmi.cold p) ip,fun _ => Nmi.timed hb p,
    fun _ hi => Nmi.actualReturn p hi⟩

end Kernel.Proofs.Direct.Rng
