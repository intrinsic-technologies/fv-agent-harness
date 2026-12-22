import Kernel.Proofs.NicAdminReply

namespace Kernel.Proofs.Direct.FlowCert
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Guarantees Kernel.Spec.Execution
open NicAdmin
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {cfg : Ena.Config} {m : Ram} {h : Nat} {cmd : ByteArray}

theorem attributesCommand (s : Kernel.Proofs.Checked.Ena.Step cfg m) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (_head : s.nic.adminHead = 1) (_ready : s.nic.resetFinished = true)
    (_ok : s.nic.ctrl.failed = false) (_host : s.nic.ctrl.hostSet = true) :
    let reply := adminCommand s (wire 1 attributeBytesArray) attrSlot
    reply.2 = 0 ∧ MacData cfg reply.1.ram := by
  obtain ⟨code,_,mac⟩ := attributes_reply dma s
  exact ⟨code,mac⟩

end Kernel.Proofs.Direct.FlowCert
