import Kernel.Proofs.DirectRegs
import X86Proofs.Instructions.Movzx.Generated.RM16.Step

namespace Kernel.Proofs.Direct.FsRecovery.Form16
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

irq_rule X86Proofs.movzx_r32_m16_step_data

def halfword (pre : List UInt8) (r : BitVec 3) (dst : BitVec 5) (am : AddrMode) : Form where
  bytes := pre ++ 0x0f :: 0xb7 :: am.modrm r :: am.tail
  book := record (pre.length+3+am.tail.length) .load (fun _ => false)
  guard x := Inside Inputs (x.ea am (pre.length+3+am.tail.length)) 2
  eval x _ :=
    let k := pre.length+3+am.tail.length
    let v := memLoad x.ram (x.ea am k) 16
    ⟨x.pc+BitVec.ofNat 64 k,x.put dst (v.setWidth 64),x.flags,.none⟩

theorem halfword_local (pre r dst am) : Local (halfword pre r dst am) := by
  apply Form.local_of_mem
  intro x m fr g
  refine ⟨g,fun sample => ?_⟩
  let k := pre.length+3+am.tail.length
  have rd := fr.load (a := x.ea am k) (n := 16) g
  rw [show (halfword pre r dst am).eval {x with ram := m} sample =
      Effect.mk (x.pc + BitVec.ofNat 64 k)
        (x.put dst ((memLoad m (x.ea am k) 16).setWidth 64)) x.flags .none from rfl]
  rw [rd]; rfl

abbrev read16 (r : BitVec 3) (am : AddrMode) : Form := halfword [] r (gprNumber 0 0 r) am

abbrev read16X (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form :=
  halfword [rex] r (Form.operandReg rex r) am

theorem read16_ok (r : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) : Verified (read16 r am) := by
  intro inst _ _ s h _ hc g
  let k := 3+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Inputs (am.addrAt s k) 2 := ea.symm ▸
    (show Inside Inputs ((project s).ea am k) 2 from g)
  have rd := BusMemory.load_ram s.external (am.addrAt s k) 16 guard.1
  have len : (read16 r am).bytes.length = k := by simp [read16,halfword,k]; omega
  have step := IRQ.Library.X86Proofs.movzx_r32_m16_step_data s a [] (by simp) (by decide)
    rfl rfl rfl rfl rfl r am hv (AddrContext.legacy s.DS am hx hb).toSeg
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low) (h.readable guard)
  refine ⟨trivial,_,step,rfl,rfl,advancePC a.ready _,?_,rfl,rfl,.memory "load"⟩
  change (project s).put (gprNumber 0 0 r) ((memLoad s.external (am.addrAt s k) 16).setWidth 64) = _
  rw [rd,ea]; rfl

theorem read16X_ok (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexNoWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (read16X rex r am) := by
  intro inst _ _ s h _ hc g
  let k := 4+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Inputs (am.addrAt s k) 2 := ea.symm ▸
    (show Inside Inputs ((project s).ea am k) 2 from g)
  have rd := BusMemory.load_ram s.external (am.addrAt s k) 16 guard.1
  have len : (read16X rex r am).bytes.length = k := by simp [read16X,halfword,k]; omega
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.movzx_r32_m16_step_data s a [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    (by rw [sc]; rfl) (by rw [sc]; exact hr.rex_w s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) r am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg)
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low)
    (by rw [sc]; exact h.readable guard)
  simp only [sc] at step
  refine ⟨trivial,_,step,rfl,rfl,advancePC a.ready _,?_,rfl,rfl,.memory "load"⟩
  change (project s).put (Form.operandReg rex r)
    ((memLoad s.external (am.addrAt s k) 16).setWidth 64) = _
  rw [rd,ea]; rfl

theorem read16_local (r am) : Local (read16 r am) := halfword_local _ _ _ _
theorem read16X_local (rex r am) : Local (read16X rex r am) := halfword_local _ _ _ _

theorem ip20865c : Site 0x20865c (read16 1 (.sib 6 (some 0) 2 (.d32 0x308))) :=
  ⟨read16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    read16_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202334 : Site 0x202334 (read16X 0x42 7 (.sib 3 (some 14) 2 (.d32 0x308))) :=
  ⟨read16X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    read16X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.FsRecovery.Form16
