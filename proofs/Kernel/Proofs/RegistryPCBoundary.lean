import Kernel.Proofs.LoaderBoundaryTracked
import Kernel.Proofs.RegistryPCSpan
import Kernel.Proofs.UserRunTables

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry.PC
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Direct
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def framed (P : Check) : Check :=
  protect (fun k a c o => P k a c o ∧ UserRun.TableFrame a c)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i n : Nat}
  {a b c model : PlatformState} {x : View} {Q : View → Prop}
  {P : Check} {S : Resume.Post} {J : Addr → UInt8 → Prop}

namespace Low

def Evidence (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k b c o => (∃ t eff, LoaderBoundary.Issued e (raiseSignal (sig k) b) t eff) ∨
    Console.Pause w e sig k b c o

def Checked (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k b c o => LoaderBoundary.Checked w e sig k b c o ∧ Evidence w e sig k b c o

open Direct.LoaderBoundary

end Low

def Tracked (J : Addr → UInt8 → Prop) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) : Check :=
  fun k b c o => LoaderBoundary.Tracked J w e sig k b c o ∧
    (Low.Evidence w e sig k b c o ∨ HighCert.Trace (fun _ => False) J w e sig k b c o)

end Kernel.Proofs.Registry.PC
