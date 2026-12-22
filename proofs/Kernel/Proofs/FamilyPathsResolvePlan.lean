import Kernel.Proofs.FamilyVectorsPollChain
import Kernel.Proofs.FamilyPathsCopyLoop
import Kernel.Proofs.FsRunResolveLocals
import Kernel.Proofs.SlotTrackRandom
import Kernel.Proofs.AssemblyStrongKernel

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.FsRun
open Assembly.Slice (TameKernel StrongTick StrongCosted)
open Direct.HighCert (mask Shadow)
open StackCopy (TimeKeep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c : PlatformState} {k l n : Nat} {x : View} {Q : View → Prop}
  {s ret : Addr} {i : Fin 16}

abbrev CopyTick := TameKernel TimeKeep (fun _ _ => False)

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
