import Kernel.Proofs.NicExecForms
import Kernel.Proofs.NetRunStores

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def dmaImm16 (am : AddrMode) (v : BitVec 16) : Form :=
  {Form.legacyStoreImm16 am v with guard := fun x => Inside Dma (x.ea am (5+am.tail.length)) 2}

theorem dmaImm16_ok (am : AddrMode) (v : BitVec 16) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) : DmaVerified (dmaImm16 am v) := by
  intro inst s h backed hc g _
  let k := 5+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Dma (am.addrAt s k) 2 := ea.symm ▸
    (show Inside Dma ((project s).ea am k) 2 from g)
  have len : (dmaImm16 am v).bytes.length = k := by
    simp [dmaImm16,Form.legacyStoreImm16,k]; omega
  have step := IRQ.Library.X86Proofs.mov_m16_imm16_step s a am hv hx hb v
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low) (backed.writable guard)
  refine ⟨g,_,step,rfl,rfl,advancePC a.ready _,rfl,rfl,?_,.memory "store"⟩
  rw [afterStep_store_external]
  apply Eq.trans (bus_write _ _ _)
  change (Write.store (am.addrAt s k) (v.signExtend 16)).bus s.external = _
  rw [ea]; rfl

theorem dma2098e2 : DmaSite 0x2098e2 (NetRun.dmaImm32 (.abs none 0 0x1608000) 1) :=
  ⟨NetRun.dmaImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem dma209915 : DmaSite 0x209915 (NetRun.dmaImm32 (.abs none 0 0x16080ac) 0x4b000102) :=
  ⟨NetRun.dmaImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem dma209920 : DmaSite 0x209920 (dmaImm16 (.abs none 0 0x16080b8) 0x200) :=
  ⟨dmaImm16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem dma20992a : DmaSite 0x20992a (dmaImm16 (.abs none 0 0x16080ba) 0x3000) :=
  ⟨dmaImm16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem dma209934 : DmaSite 0x209934 (dmaImm16 (.abs none 0 0x16080bc) 1) :=
  ⟨dmaImm16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem dma206e74 : DmaSite 0x206e74 (NetRun.dma8X 0x40 7 (.sib 0 (some 1) 0 .none)) :=
  ⟨NetRun.dma8X_ok _ _ _ (by unfold RexPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.FlowCert
