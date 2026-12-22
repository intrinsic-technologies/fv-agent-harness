import Kernel.Proofs.AssemblyQueueDisable
import Kernel.Proofs.NicExecCommandAdvance

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec.Admin
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry NicAdmin.Submit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {i j k l h t start : Nat} {regs r : Regs}
  {sp ptr dst ret p : Addr} {m n : Ram}

open Kernel.Proofs.Direct.EgressRun (BootCq AdminCq)

theorem Returned.bootCq (out : Returned w e sig sp ptr dst ret h i x j y)
    (hb : Booted pin w e b) (carry : AdminCq w e sig b)
    (cur : Cursor w e sig b t regs start h i x)
    (call : Call w e sp ptr ret h (request h) x)
    (src : BootCq e sig b i x) : BootCq e sig b j y := by
  obtain ⟨_,_,sent,path⟩ := out.cut
  have issued := carry call (cur.pre.submit cur.caller.events.dma cur.caller.admin
    cur.caller.aenq) sent.signal src
  exact issued.adminPoll hb path

end Kernel.Proofs.Direct.NicExec.Admin
