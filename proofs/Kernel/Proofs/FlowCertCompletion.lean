import Kernel.Proofs.FlowCertDecode
import Kernel.Proofs.NicAdminPublish

namespace Kernel.Proofs.Direct.FlowCert
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Guarantees Kernel.Spec.Execution
open NicAdmin
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {cfg : Ena.Config} {m : Ram} {h : Nat} {cmd : ByteArray} {d : Ena.Device}

theorem attributesDevice (s : Kernel.Proofs.Checked.Ena.Step cfg m) (_head : s.nic.adminHead = 1) :
    (adminCommand s (wire 1 attributeBytesArray) attrSlot).1.nic = s.nic := by
  rw [attributesBody]
  simp only [RunService.field_nic,RunService.bytes_nic]

theorem attributesNotify (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (regs : NicBar.AdminRegs cfg s.ram) (head : s.nic.adminHead = 1)
    (ready : s.nic.resetFinished = true) (ok : s.nic.ctrl.failed = false)
    (host : s.nic.ctrl.hostSet = true) (openAQ : s.nic.ctrl.wedged = false)
    (bytes : AqBytes s.ram 1 (wire 1 attributeBytesArray)) :
    let t := adminNotify i s 2
    t.nic = completedDevice s.nic i 2 ∧ (t.nic.ctrl.failed = false → Reply cfg t.ram) := by
  let u := putField s (slot 1 + 4) 60 0
  have same : u.nic = s.nic := clearedSlot s dma 1
  have next : u.nic.adminHead = 1 := by rw [same,head]
  have effect := attributesCommand u dma next (by rw [same,ready]) (by rw [same,ok])
    (by rw [same,host])
  obtain ⟨device,run⟩ := wireDevice (d := s.nic) s i dma regs head (by decide) openAQ bytes
    ⟨effect.1,(attributesDevice u next).trans same⟩
  rw [show (if i.adminError != 0 then s.nic else s.nic) = s.nic by split <;> rfl] at device
  exact ⟨device,((admin_one_reply dma i s head openAQ bytes).out run).2⟩

end Kernel.Proofs.Direct.FlowCert
