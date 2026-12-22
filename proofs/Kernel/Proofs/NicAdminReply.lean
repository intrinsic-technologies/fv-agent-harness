import Kernel.Proofs.NicAdminAcq
import Kernel.Proofs.FlowCertDmaCommand
import Kernel.Proofs.RunServiceFields
import Kernel.Proofs.ServiceTailStage
import Kernel.Proofs.LoaderSpanMemory
import Kernel.Spec.Guarantees.NicStatus

namespace Kernel.Proofs.Direct.NicAdmin

open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Service
openEnaInternals

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {cfg : Ena.Config} {m : Ram}

abbrev MacData (cfg : Ena.Config) (r : Ram) :=
  LoaderSpan.Contents r (BitVec.ofNat 64 (attrSlot + 32)) cfg.mac.toBytes

private theorem mac_written (dma : cfg.dma = c6iMetalLayout.nicDma) (s : Kernel.Proofs.Checked.Ena.Step cfg m) :
    let t := putBytes s (attrSlot+32) cfg.mac.toBytes
    t.nic = s.nic ∧ MacData cfg t.ram := by
  have size : cfg.mac.toBytes.size = 6 := rfl
  have h := acq_put dma s (a := attrSlot+32) (n := cfg.mac.toBytes.size)
    (fun j => cfg.mac.toBytes[j]!) (by decide) (by rw [size]; decide)
  refine ⟨h.1, ?_⟩
  dsimp only [putBytes]
  rw [h.2]
  apply LoaderSpan.Contents.of_bytes (by rw [size]; decide)
  intro j hj
  have bound : (BitVec.ofNat 64 (attrSlot + 32)).toNat = attrSlot + 32 := by decide
  have fits : attrSlot + 32 + cfg.mac.toBytes.size ≤ 2^64 := by rw [size]; decide
  rw [peek_put _ _ _ _ _ fits,addr_sum _ _ (by omega),bound,ite_eq_left (by omega),
    Nat.add_sub_cancel_left]
  simp [hj]

theorem attributes_body (dma : cfg.dma = c6iMetalLayout.nicDma) (s : Kernel.Proofs.Checked.Ena.Step cfg m) :
    let t := putField (putBytes s (attrSlot + 32) cfg.mac.toBytes) (attrSlot + 40) 4 9216
    MacData cfg t.ram := by
  have h := mac_written dma s
  dsimp only
  rw [(acq_field dma _ 9216 (a := attrSlot+40) (n := 4) (by decide) (by decide)).2]
  apply h.2.frame
  apply Frame.block _ _ _ _ (by decide)
  intro p hp
  change 0x1602060 ≤ p.toNat ∧ p.toNat < 0x1602066 at hp
  left
  change p.toNat < 0x1602068
  omega

theorem attributes_reply (dma : cfg.dma = c6iMetalLayout.nicDma) (s : Kernel.Proofs.Checked.Ena.Step cfg m) :
    let reply := adminCommand s (wire 1 FlowCert.attributeBytesArray) attrSlot
    reply.2 = 0 ∧ reply.1.nic = s.nic ∧ MacData cfg reply.1.ram := by
  rw [FlowCert.attributesBody]
  dsimp only
  refine ⟨rfl,?_,attributes_body dma _⟩
  simp only [RunService.field_nic,RunService.bytes_nic]

structure Reply (cfg : Ena.Config) (r : Ram) : Prop where
  id : ramReadU16 r (BitVec.ofNat 64 attrSlot) = 1
  status : ramReadU16 r (BitVec.ofNat 64 attrSlot + 2) = 0x100
  mac : MacData cfg r

theorem Reply.reported {w : InitialWorld} {b : PlatformState}
    (h : Reply b.nic.cfg b.cpu.external) (hw : b.nic.cfg.mac = w.deviceMac)
    (head : b.nic.dev.adminHead = 2) (clean : b.nic.dev.ctrl.failed = false) :
    ReportedMac w b :=
  ⟨hw,head,clean,h.id,h.status,h.mac.read.trans (congrArg PacketFilter.MacAddr.toBytes hw)⟩

end Kernel.Proofs.Direct.NicAdmin
