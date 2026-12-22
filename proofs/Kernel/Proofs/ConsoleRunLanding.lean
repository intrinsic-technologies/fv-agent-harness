import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.AssemblySliceRoute
import Kernel.Proofs.ConsoleRunRoute

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open RunGuardCold

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i j k l n : Nat} {Z : Resume.Post} {S : Invariant}

structure LoggedPrefix (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (l : Nat) : Prop where
  history : Assembly.Slice.History w e sig b l
  inv : ∀ t ≤ l, Assembly.ConsoleInvariant w e sig b t (traceWith e sig b t)
  checked : ∀ t < l, Checked Kernel.Proofs.selectedDestination w e (traceWith e sig b) (obsWith e sig b) t

theorem LoggedPrefix.step (p : LoggedPrefix w e sig b l) (lt : k < l) :
    Assembly.ConsoleInvariant w e sig b (k+1) (traceWith e sig b (k+1)) ∧
      (Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) →
        Checked Kernel.Proofs.selectedDestination w e (traceWith e sig b) (obsWith e sig b) k) :=
  ⟨p.inv _ lt,fun _ => p.checked k lt⟩

end Kernel.Proofs.Direct.Console
