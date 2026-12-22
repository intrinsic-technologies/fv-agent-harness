import Kernel.Proofs.HighCertSlotWitness
import Kernel.Proofs.NanoTimeAccess
import Kernel.Proofs.NanoTimeJournalError

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i j k : Nat}
variable {u : Fin 16} {b₀ b : PlatformState} {ip : Addr} {J : Addr → UInt8 → Prop}

def Sample (J : Addr → UInt8 → Prop) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) (b₀ : PlatformState) (k : Nat) :=
  (traceWith e sig b₀ k).cpu.RIP = 0x2074f0 ∧
    ∃ t, HighCert.Witness (fun _ => False) J w e sig k
      (traceWith e sig b₀ k) (traceWith e sig b₀ (k+1)) (obsWith e sig b₀ k)
      t 0x2074f0 ClockRead.form

end Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
