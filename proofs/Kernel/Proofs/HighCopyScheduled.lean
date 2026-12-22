import Kernel.Proofs.HighCertSlotScheduled
import Kernel.Proofs.HighCopyPosition
import Kernel.Proofs.HighCopyRanges
import Kernel.Proofs.HighCopyStaged
import Kernel.Proofs.HighCopyTransport

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open Direct.HighCopy (Stable Log Post cost journal kva ZeroPost FillPost
  Staged TxLog RxLog Logged)
open Direct.HighCert (copied FillJournal)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i n off len : Nat}
variable {a d dst s ret src va : Addr} {b c : PlatformState} {o : StepObs} {x : View}
variable {D : Addr → Prop} {J : Addr → UInt8 → Prop} {I : Resume.Post}
variable {slot : Fin 16} {m : Ram}

theorem Trace.logged (h : Trace D J w e sig i b c o) :
    Logged J (storesAt e (raiseSignal (sig i) b)) :=
  fun _ _ hit low ist => h.journal hit low ist

open Kernel.Proofs.Checked.Ena

end Kernel.Proofs.Direct.SlotModel.HighCert
