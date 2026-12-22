import X86Proofs.Instructions.Or.Generated.AccImm32.Step
import Kernel.Proofs.GprFamilyRegs
import Kernel.Proofs.NetRunStores

namespace Kernel.Proofs.Direct.NicAdmin.Submit
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open FlowCert
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def dma8 (r : BitVec 3) (am : AddrMode) : Form :=
  {Form.store8 r am with guard := fun x => Inside Dma (x.ea am (2+am.tail.length)) 1}

theorem dma8_ok (r : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (hs : (gprNumber 0 0 r).toNat < 4) :
    DmaVerified (dma8 r am) := by
  intro inst s h backed hc g _
  let k := 2+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Dma (am.addrAt s k) 1 := ea.symm ▸
    (show Inside Dma ((project s).ea am k) 1 from g)
  have len : (dma8 r am).bytes.length = k := by simp [dma8,Form.store8,k]; omega
  have step := IRQ.Library.X86Proofs.mov_m8_r8_step s a [] (by simp) (by decide)
    rfl rfl rfl r am hv (AddrContext.legacy s.DS am hx hb).toSeg
    (.inr hs) (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low)
    (backed.writable guard)
  refine ⟨g,_,step,rfl,rfl,advancePC a.ready _,rfl,rfl,?_,.memory "store"⟩
  rw [afterStep_store_external]
  apply Eq.trans (bus_write _ _ _)
  change (Write.store (am.addrAt s k) (((project s).reg (gprNumber 0 0 r)).setWidth 8)).bus
    s.external = _
  rw [ea]; rfl

theorem dma209db9 : DmaSite 0x209db9 (NetRun.dma16X 0x44 5 (.base 0 (.d32 0x1601000))) :=
  ⟨NetRun.dma16X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip209dc1 : Site 0x209dc1 (Form.read8 1 (.base 7 (.d8 2))) :=
  ⟨Form.read8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,Form.read8_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem dma209dc5 : DmaSite 0x209dc5 (dma8 1 (.base 0 (.d32 0x1601002))) :=
  ⟨dma8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl (by decide),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

irq_rule X86Proofs.or_rax_imm32_step

def aqAddress : Form :=
  Form.alu (0x48 :: 0x0d :: immBytes 32 0x1601000) 0 1 fun x q =>
    orSpec (oracleBit q) x.regs[0] ((0x1601000#32).signExtend 64)

theorem ip209dcb : Site 0x209dcb aqAddress := by
  refine ⟨?_,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩
  apply Form.alu_ok (.inl rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.or_rax_imm32_step s h 0x48 0x1601000
    (by unfold RexWPrefix; decide) hc lo

theorem ip209dd1 : Site 0x209dd1 (Form.imm32 0xb9 1) :=
  ⟨Form.imm32_ok _ _ (by decide),Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209dd6 : Site 0x209dd6 (Form.nop [0x66,0x2e] (.sib 0 (some 0) 0 (.d32 0))) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.nop_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209def : Site 0x209def (Form.read8 0 (.base 7 (.d8 3))) :=
  ⟨Form.read8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,Form.read8_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip209df3 : Site 0x209df3 (Form.move32X 0x44 0xe9) :=
  ⟨Form.move32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,Form.move32X_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip209df6 : Site 0x209df6 (PrepPci.shl32 0xe1 6) :=
  ⟨PrepPci.shl32_ok _ _ rfl rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem dma209df9 : DmaSite 0x209df9 (dma8 0 (.sib 6 (some 1) 0 (.d8 3))) :=
  ⟨dma8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl (by decide),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.NicAdmin.Submit
