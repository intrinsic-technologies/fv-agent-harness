import Kernel.Proofs.NicBarSlotKernel
import Kernel.Proofs.DmaRunPollSlot
import Kernel.Proofs.NetRunDestroyHistory
import Kernel.Proofs.RunServiceHeldBytes
import Kernel.Proofs.RunServiceRunning

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Proofs.Checked.Ena
open RunService (Active Held Reading)
open NetRun.Destroy (Pending NoUserReply)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld}
  {b x : PlatformState} {k h : Nat} {live : List RxCompletion}
  {c : RxCompletion} {cmd : DestroyCommand}

theorem kernelBell {i j off : Nat} {next : Addr} {src : BitVec 3} {y : PlatformState}
    (hit : NicBar.KernelResult w e sig next off src i x j y) :
    Bell w e sig next off src i x j y := by
  obtain ⟨l,z,o,idx,path,mt,_,edge,ret⟩ := hit.last
  exact ⟨hit.slotResult,l,z,o,idx,path.map (fun _ _ _ _ _ irq =>
    ⟨⟨irq.interruption,irq.replays⟩,irq.priv.1⟩),mt,edge,ret⟩

end Kernel.Proofs.Direct.DmaRun
