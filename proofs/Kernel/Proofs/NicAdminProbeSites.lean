import Kernel.Proofs.NicBarRxStores
import Kernel.Proofs.FsRecoveryForms
import Kernel.Proofs.EntryRestoreNicSites

namespace Kernel.Proofs.Direct.NicAdmin
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open FlowCert
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def dma16 (r : BitVec 3) (am : AddrMode) : Form :=
  {NicBar.store16 r am with guard := fun x => Inside Dma (x.ea am (3+am.tail.length)) 2}

theorem dma16_ok (r : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) : DmaVerified (dma16 r am) := by
  intro inst s h backed hc g _
  let k := 3+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Dma (am.addrAt s k) 2 := ea.symm ▸
    (show Inside Dma ((project s).ea am k) 2 from g)
  have len : (dma16 r am).bytes.length = k := by simp [dma16,NicBar.store16,k]; omega
  have step := IRQ.Library.X86Proofs.mov_m16_r16_step s a [0x66]
    (by simp [scanPrefix_66]) (by decide) rfl rfl rfl rfl r am hv
    (AddrContext.osz s.DS am hx hb).toSeg
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low) (backed.writable guard)
  refine ⟨g,_,step,rfl,rfl,advancePC a.ready _,rfl,rfl,?_,.memory "store"⟩
  rw [afterStep_store_external]
  apply Eq.trans (bus_write _ _ _)
  change (Write.store (am.addrAt s k) (((project s).reg (gprNumber 0 0 r)).setWidth 16)).bus s.external = _
  rw [ea]; rfl

def store16X (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form :=
  {NetRun.dma16X rex r am with guard := fun x => Inside Workspace (x.ea am (4+am.tail.length)) 2}

theorem store16X_ok (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexNoWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (store16X rex r am) := by
  intro inst _ _ s h _ hc g
  let k := 4+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Workspace (am.addrAt s k) 2 := ea.symm ▸
    (show Inside Workspace ((project s).ea am k) 2 from g)
  have len : (store16X rex r am).bytes.length = k := by simp [store16X,NetRun.dma16X,k]; omega
  have sc := scanContext_66_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.mov_m16_r16_step s a [0x66,rex]
    (by simp [scanPrefix_66,hr.rexPrefix.scanPrefix]) (by simp)
    (by rw [sc]; exact hr.operand_size_osz s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) r am hv
    (by rw [sc]; exact (AddrContext.oszRex _ _ am hx hb).toSeg)
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low)
    (by rw [sc]; exact h.writable guard)
  simp only [sc] at step
  refine ⟨g,_,step,rfl,rfl,advancePC a.ready _,rfl,rfl,?_,.memory "store"⟩
  rw [afterStep_store_external]
  apply Eq.trans (bus_write _ _ _)
  change (Write.store (am.addrAt s k) (((project s).reg (Form.operandReg rex r)).setWidth 16)).bus
    s.external = _
  rw [ea]; rfl

namespace Probe

theorem ip208cce : Site 0x208cce (FsRecovery.Form16.read16 0 (.rip 0x421d0d)) :=
  ⟨FsRecovery.Form16.read16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    FsRecovery.Form16.read16_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip208cd5 : Site 0x208cd5 (PrepMap.lea32X 0x44 7 (.base 0 (.d8 1))) :=
  ⟨PrepMap.lea32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip208cd9 : Site 0x208cd9 (store16X 0x44 7 (.rip 0x421d01)) :=
  ⟨store16X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip208ce5 : Site 0x208ce5 (Form.imm32 0xba 0xfffffffe) :=
  ⟨Form.imm32_ok _ _ (by decide),
    Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip208cea : Site 0x208cea (PrepMap.sub32 0xc2) :=
  ⟨PrepMap.sub32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip208cec : DmaSite 0x208cec (dma16 2 (.abs none 0 0x1600000)) :=
  ⟨dma16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip208cf4 : Site 0x208cf4 (PrepPci.orImm32 0xc9 0x80000) :=
  ⟨PrepPci.orImm32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip209c60 : Site 0x209c60 (FsRecovery.Form16.read16 0 (.rip 0x420d7b)) :=
  ⟨FsRecovery.Form16.read16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    FsRecovery.Form16.read16_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209c67 : Site 0x209c67 (PrepMap.lea32 3 (.base 0 (.d8 1))) :=
  ⟨PrepMap.lea32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip209c6a : Site 0x209c6a (NicBar.store16 3 (.rip 0x420d71)) :=
  ⟨NicBar.store16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip209c74 : Site 0x209c74 (Form.imm32 0xba 0xfffffffe) :=
  ⟨Form.imm32_ok _ _ (by decide),
    Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209c79 : Site 0x209c79 (PrepMap.sub32 0xc2) :=
  ⟨PrepMap.sub32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip209c7b : DmaSite 0x209c7b (dma16 2 (.abs none 0 0x1600000)) :=
  ⟨dma16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip209c83 : Site 0x209c83 (PrepPci.orImm32 0xc9 0x580000) :=
  ⟨PrepPci.orImm32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip209c89 : Site 0x209c89 (Form.imm32 0xb8 0xa800005c) :=
  ⟨Form.imm32_ok _ _ (by decide),
    Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

end Probe
end Kernel.Proofs.Direct.NicAdmin
