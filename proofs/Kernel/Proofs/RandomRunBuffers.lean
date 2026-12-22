import Kernel.Proofs.UserCopyRunBuffers
import Kernel.Proofs.RandomRunUserBytes
import Kernel.Proofs.HighCertShadow

namespace Kernel.Proofs.Direct.SlotModel.RandomRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.RandomRun (capped)
open Kernel.Proofs.Direct.HighCert (mask)
open Kernel.Proofs.Direct.UserCopy.Bulk (Buffers Success journal)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {i : Fin 16} {x y z : View} {va raw p : Addr} {v : UInt8}

theorem copyLog (log : journal true y.ram i va 0x629980 (bump (capped raw)).toNat p v) :
    UserWrite i p v :=
  rxJournal (m := y.ram) (va := va) (n := (bump (capped raw)).toNat) log

end Kernel.Proofs.Direct.SlotModel.RandomRun
