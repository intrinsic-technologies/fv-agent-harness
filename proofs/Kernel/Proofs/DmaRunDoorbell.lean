import Kernel.Proofs.DmaRunResultSlot
import Kernel.Proofs.DmaRunPollSlot
import Kernel.Proofs.RunNmiSlot

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Proofs.Checked.Ena
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld}
  {b x y : PlatformState} {k j : Nat} {next : Addr} {off : Nat} {src : BitVec 3}

theorem Bell.logs (h : Bell w e sig next off src k x j y)
    (start : traceWith e sig b k = x) (cover : CoveredPrefix e sig b k) :
    KernelReplay e sig b k (j-1) := by
  obtain ⟨l,z,_,rfl,path,_⟩ := h.last
  intro i lo hi
  have tick := (path.traced start cover).2.2 i lo hi
  exact ⟨tick.2,tick.1.2⟩

end Kernel.Proofs.Direct.DmaRun
