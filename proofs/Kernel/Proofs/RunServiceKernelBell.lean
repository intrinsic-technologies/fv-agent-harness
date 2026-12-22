import Kernel.Proofs.NicBarSlotKernel
import Kernel.Proofs.DmaRunPollSlot

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunService
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld}
  {b x y : PlatformState} {k j h : Nat} {m : Ram} {c : RxCompletion} {live : List RxCompletion}
  {next : Addr} {off : Nat} {src : BitVec 3}

theorem kernel_bell (r : NicBar.KernelResult w e sig next off src k x j y) :
    DmaRun.Bell w e sig next off src k x j y := by
  obtain ⟨l,z,o,idx,path,mt,_,ed,ret⟩ := r.last
  exact ⟨r.slotResult,l,z,o,idx,path.map (fun _ _ _ _ _ s =>
    ⟨⟨s.interruption,s.replays⟩,s.priv.1⟩),mt,ed,ret⟩

end Kernel.Proofs.Direct.RunService
