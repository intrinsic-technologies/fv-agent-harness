import Kernel.Proofs.DwordCompareOnline
import Kernel.Proofs.HighCopyStackSecure
import Kernel.Proofs.NetRunTxGuard

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Checked.Ena Kernel.Spec.Elf
open Direct.HighCert (Backing Policy Protects)
open Direct.RunService (Active)
open Kernel.Proofs.Direct.SlotModel.NetRun.Send (Fits)
open Kernel.Proofs.Direct.SlotModel.DwordCompare (NetCall)
open Kernel.Proofs.Direct.ProcessRun (lm)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {k h n : Nat} {b base : PlatformState} {live : List RxCompletion} {x : View}
variable {D : Addr → Prop} {J : Addr → UInt8 → Prop} {Q : View → Prop} {I : Resume.Post}

def NoRxVisit (D : Addr → Prop) (J : Addr → UInt8 → Prop) (w : InitialWorld)
    (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun i a c o => Secure D J w e sig i a c o ∧ RunControl a ∧ a.cpu.RIP ≠ lm.rxCopyEntryPc

end Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert
