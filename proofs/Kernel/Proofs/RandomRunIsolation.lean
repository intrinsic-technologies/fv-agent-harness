import Kernel.Proofs.UserRunFrame
import Kernel.Proofs.HighCertPublic

namespace Kernel.Proofs.Direct.SlotModel.RandomRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def UserWrite (i : Fin 16) (p : Addr) (_ : UInt8) := (c6iMetalLayout.slotRange i).contains p

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k l n : Nat}
variable {i j : Fin 16} {p : Addr} {v : UInt8} {b c : PlatformState} {o : StepObs}

theorem userWrite {m : Ram} {va : Nat} (h : userByteAddress m i va true p) (v : UInt8) :
    UserWrite i p v := userByteAddress_in_slot h

theorem protects (hw : valid w) (i : Fin 16) : HighCert.Protects w (UserWrite i) :=
  fun _ _ write hp => (UserRun.fixed_away (i := i) hw hp).1 write

end Kernel.Proofs.Direct.SlotModel.RandomRun
