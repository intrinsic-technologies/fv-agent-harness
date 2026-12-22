import Kernel.Proofs.NicBarConfig
import Kernel.Proofs.NicBarSetup

namespace Kernel.Proofs.Direct.NicBar
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
  {b c : PlatformState} {cfg : Ena.Config} {m n : Ram}

def programResponse (m : Ram) := store (store m Reg.mmioResp 0x1600000) (Reg.mmioResp+4) 0

theorem restFrame (cfg : Ena.Config) (h : Frame OutsideIST m n) :
    Frame (Service.Shadow.Rest cfg) m n :=
  h.mono fun p hp => barOutside cfg p hp.1

end Kernel.Proofs.Direct.NicBar
