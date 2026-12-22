import Kernel.Proofs.VisitTokenFiles
import Kernel.Proofs.ProcessOutsideDenied
import Kernel.Proofs.NicBarNetTxHead

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Token
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

/-- Both the service reply and the denial for other callers preserve peer file state. -/
theorem withPeers : ProcessOutside.NumberWithPeers 36 := by
  intro w e sig b j i n ip entry call num
  by_cases svc : Transport.service KernelLinkMap.pinned (traceWith e sig b) j
  · obtain rfl := SlotModel.NetRow.serviceSlot entry.src svc
    obtain ⟨_,path⟩ := plan entry call (BitVec.eq_of_toNat_eq num) svc
    apply (path.toPrefix.map (Q := ProcessOutside.FileTick) fun _ _ _ _ _ step =>
      ⟨step.priv,step.records,step.pool⟩).weaken
    intro l c out
    exact ⟨out.stop,fun v ne => (out.held v ne).mono fun _ hp => hp.held⟩
  exact ProcessOutside.refusedWithPeers entry call (.inr ⟨.inr num,svc⟩)

end Kernel.Proofs.Direct.ProcessFiles.Token
