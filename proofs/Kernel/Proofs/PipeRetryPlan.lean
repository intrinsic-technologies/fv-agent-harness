import Kernel.Proofs.PipeRetryHistory
import Kernel.Proofs.ProcessPipeCallPark

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PipeRetry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open RunGuardCold ProcessPipeCall
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
set_option autoImplicit false
set_option maxRecDepth 8192

def RetryPost (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (u : Option Slot) (ret : Addr) (idle flag : Bool) (number : Addr) (k l j t : Nat)
    (i : Slot) (p : Rings.Pipe) (wr : Bool) (a : PlatformState) (m : Nat) : Resume.Post :=
  fun r y =>
    let s := traceWith e sig b
    ParkReturn w e sig b u ret idle flag number t a m r y ∧ AttemptFrame i a y ∧
    (r ≤ l →
      (y.cpu.GPR[0] = kBlock → ∀ v, t ≤ v → v < r → ∀ xs, ¬ Commit s k v p wr xs) ∧
      (y.cpu.GPR[0] ≠ kBlock → Next s i j l → AttemptReturn s i r l →
        AttemptResult s k i j t r l p wr))

end Kernel.Proofs.Direct.PipeRetry
