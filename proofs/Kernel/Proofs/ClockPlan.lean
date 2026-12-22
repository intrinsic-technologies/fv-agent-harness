import Kernel.Proofs.ColdPhase
import Kernel.Proofs.ClockExit
import Kernel.Proofs.RngLift

namespace Kernel.Proofs.Direct.Clock
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

open Kernel.Spec.Guarantees.Definitions
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {b c d : PlatformState} {i j k n : Nat}

abbrev trace (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) :=
  traceWith e sig b

structure Timestamp (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (k : Nat) : Prop where
  pc : (trace e sig b k).cpu.RIP = 0x2074f0
  clear : ¬ Resume.Pending (raiseSignal (sig k) (trace e sig b k))
  issued : Edge e sig k (trace e sig b k) (trace e sig b (k+1)) {}
  low : (trace e sig b (k+1)).cpu.GPR[0] =
    ((e.clock.sample k).extractLsb' 0 32).setWidth 64
  high : (trace e sig b (k+1)).cpu.GPR[2] =
    ((e.clock.sample k).extractLsb' 32 32).setWidth 64

def Done (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) : Resume.Post :=
  fun j c => ∃ i k, 54 ≤ i ∧ i+8 ≤ k ∧ k+10 ≤ j ∧
    Rng.Returned e b (trace e sig b i) ∧ Timestamp e sig b k ∧
    ∃ x y, Rng.Outcome e b x ∧ Post x e.bootEpochSec.toBitVec (e.clock.sample k) y ∧
      Matches y (view c)

end Kernel.Proofs.Direct.Clock
