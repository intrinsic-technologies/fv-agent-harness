import Kernel.Proofs.RamfsThroughNicFrame
import Kernel.Proofs.NicExecResponse

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Ramfs
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {m n : Ram} {e : PlatformEnv} {b c : PlatformState}
  {sig : SignalSchedule} {i : Nat} {regs : Regs}

theorem Ready.response (r : Ready w b.cpu.external) (hw : valid w)
    (h : NicExec.ReadSequence w e b c) : Ready w c.cpu.external :=
  r.nic hw h.frame

end Kernel.Proofs.Direct.Ramfs
