import Kernel.Proofs.EgressRunTemplate
import Kernel.Proofs.IngressRunAddress

namespace Kernel.Proofs.Direct.SlotModel.EgressRun.Filter
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.PacketFilter
open Direct.IngressFilter (Installed cfgField low32)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem Settings.ingress {m : Ram} {cfg : FilterConfig} (q : Settings m cfg) :
    Installed m cfg := by
  refine ⟨q.peer,q.self,?_,?_,?_⟩
  · rw [cfgField,q.host,low32,BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
      BitVec.setWidth_eq]
  · rw [cfgField,q.provider,low32,BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
      BitVec.setWidth_eq]
  · rw [cfgField,q.port,low32,BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
      UInt16.toBitVec_toUInt32]

end Kernel.Proofs.Direct.SlotModel.EgressRun.Filter
