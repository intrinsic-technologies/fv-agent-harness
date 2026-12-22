import Kernel.Proofs.NetRunPickRule
import Kernel.Proofs.SysTransitionSchedule
import Kernel.Proofs.ConsoleRunRegister
import Kernel.Proofs.IngressRunMaskState
import Kernel.Proofs.NicExecCommandBetween
import Kernel.Proofs.TrapLandingCleanCall

namespace Kernel.Proofs.Direct.NetRun.Pick
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

net_pick_check start
net_pick_check call_pick
net_pick_check scan_enter
net_pick_check scan_seed
net_pick_check save_call
net_pick_check restore_call
net_pick_check root_call
net_pick_check segments_call
net_pick_check write_owner
net_pick_check write_current

end Kernel.Proofs.Direct.NetRun.Pick
