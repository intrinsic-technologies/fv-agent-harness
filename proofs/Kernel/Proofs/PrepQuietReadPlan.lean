import Kernel.Proofs.HighCertSlotScheduled
import Kernel.Proofs.PrepQuietReadResult

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Transport
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000
open Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Statement Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions

structure Scheduled (w : InitialWorld) (e : PlatformEnv) (i : Fin 16) (s ret : Addr)
    (b c : PlatformState) : Prop where
  result : HighCert.Result (fun _ => False) w e b (Post i s ret (view b)) c
  back : Returned s ret c.cpu.GPR[0] (view b) (view c)
  keep : Direct.HighCert.Backing b.cpu.external c.cpu.external

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b c : PlatformState}
  {i : Fin 16} {s ret : Addr} {k : Nat}

end Kernel.Proofs.Direct.SlotModel.SysRead
