import Kernel.Proofs.NicAdminLoad
import Kernel.Proofs.FsRecoveryForms

namespace Kernel.Proofs.Direct.NicAdmin
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open FlowCert
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def read16 (r : BitVec 3) (am : AddrMode) : Form :=
  load (0x0f :: 0xb7 :: am.modrm r :: am.tail) (3+am.tail.length) 16 (gprNumber 0 0 r) am

def read16X (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form :=
  load (rex :: 0x0f :: 0xb7 :: am.modrm r :: am.tail) (4+am.tail.length) 16
    (Form.operandReg rex r) am

theorem read16_ok (r : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) : VerifiedLoad (read16 r am) := by
  intro inst s h backed hc g _
  let k := 3+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Dma (am.addrAt s k) 2 := ea.symm ▸
    (show Inside Dma ((project s).ea am k) 2 from g)
  have rd := BusMemory.load_ram s.external (am.addrAt s k) 16 guard.1
  have len : (read16 r am).bytes.length = k := by simp [read16,load,k]; omega
  have step := IRQ.Library.X86Proofs.movzx_r32_m16_step_data s a [] (by simp) (by decide)
    rfl rfl rfl rfl rfl r am hv (AddrContext.legacy s.DS am hx hb).toSeg
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low) (readable backed guard)
  refine ⟨rfl,_,step,by rw [len]; rfl,rfl,advancePC a.ready _,?_,rfl,rfl,.memory "load"⟩
  change (project s).put (gprNumber 0 0 r) ((memLoad s.external (am.addrAt s k) 16).setWidth 64) = _
  rw [rd,ea]; rfl

theorem read16X_ok (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexNoWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    VerifiedLoad (read16X rex r am) := by
  intro inst s h backed hc g _
  let k := 4+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Dma (am.addrAt s k) 2 := ea.symm ▸
    (show Inside Dma ((project s).ea am k) 2 from g)
  have rd := BusMemory.load_ram s.external (am.addrAt s k) 16 guard.1
  have len : (read16X rex r am).bytes.length = k := by simp [read16X,load,k]; omega
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.movzx_r32_m16_step_data s a [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    (by rw [sc]; rfl) (by rw [sc]; exact hr.rex_w s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) r am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg)
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low)
    (by rw [sc]; exact readable backed guard)
  simp only [sc] at step
  refine ⟨rfl,_,step,by rw [len]; rfl,rfl,advancePC a.ready _,?_,rfl,rfl,.memory "load"⟩
  change (project s).put (Form.operandReg rex r)
    ((memLoad s.external (am.addrAt s k) 16).setWidth 64) = _
  rw [rd,ea]; rfl

theorem ip208d10 : LoadSite 0x208d10 (read16 0 (.abs none 0 0x1600000)) :=
  ⟨read16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    stable _ _ _ _ _,by decide +kernel⟩

theorem ip208d42 : LoadSite 0x208d42 (read16 0 (.abs none 0 0x1600002)) :=
  ⟨read16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    stable _ _ _ _ _,by decide +kernel⟩

theorem ip209ca0 : LoadSite 0x209ca0 (read16 0 (.abs none 0 0x1600000)) :=
  ⟨read16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    stable _ _ _ _ _,by decide +kernel⟩

theorem ip209cd0 : LoadSite 0x209cd0 (read16 0 (.abs none 0 0x1600002)) :=
  ⟨read16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    stable _ _ _ _ _,by decide +kernel⟩

theorem ip209222 : LoadSite 0x209222 (read16X 0x45 1 (.sib 15 (some 2) 0 .none)) :=
  ⟨read16X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    stable _ _ _ _ _,by decide +kernel⟩

theorem ip20936a : LoadSite 0x20936a (read16X 0x45 1 (.sib 15 (some 2) 0 .none)) :=
  ⟨read16X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    stable _ _ _ _ _,by decide +kernel⟩

end Kernel.Proofs.Direct.NicAdmin
