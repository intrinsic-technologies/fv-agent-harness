import Kernel.Proofs.FlowCertDma
import Kernel.Proofs.StoreSmall
import Kernel.Proofs.StoreRex

namespace Kernel.Proofs.Direct.NetRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open FlowCert
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

irq_rule X86Proofs.mov_m16_r16_step
irq_rule X86Proofs.mov_m16_imm16_prefix_step

def dmaImm32 (am : AddrMode) (v : BitVec 32) : Form where
  bytes := 0xc7 :: am.modrm 0 :: (am.tail ++ immBytes 32 v)
  book := record (6+am.tail.length) .store (fun _ => false)
  guard x := Inside Dma (x.ea am (6+am.tail.length)) 4
  eval x _ :=
    let k := 6+am.tail.length
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,x.flags,.store (x.ea am k) (v.signExtend 32)⟩

theorem dmaImm32_ok (am : AddrMode) (v : BitVec 32) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) : DmaVerified (dmaImm32 am v) := by
  intro inst s h backed hc g _
  let k := 6+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Dma (am.addrAt s k) 4 := ea.symm ▸
    (show Inside Dma ((project s).ea am k) 4 from g)
  have len : (dmaImm32 am v).bytes.length = k := by
    simp [dmaImm32,k]; omega
  have step := IRQ.Library.X86Proofs.mov_m32_imm32_step s a [] (by simp) (by decide)
    rfl rfl rfl rfl am hv (AddrContext.legacy s.DS am hx hb).toSeg v
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low)
    (backed.writable guard)
  refine ⟨g,_,step,rfl,rfl,advancePC a.ready _,rfl,rfl,?_,.memory "store"⟩
  rw [afterStep_store_external]
  apply Eq.trans (bus_write _ _ _)
  change (Write.store (am.addrAt s k) (v.signExtend 32)).bus s.external = _
  rw [ea]; rfl

def dma8X (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form :=
  {Form.store8X rex r am with guard := fun x => Inside Dma (x.ea am (3+am.tail.length)) 1}

theorem dma8X_ok (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    DmaVerified (dma8X rex r am) := by
  intro inst s h backed hc g _
  let k := 3+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Dma (am.addrAt s k) 1 := ea.symm ▸
    (show Inside Dma ((project s).ea am k) 1 from g)
  have len : (dma8X rex r am).bytes.length = k := by
    simp [dma8X,Form.store8X,k]; omega
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr
  have step := IRQ.Library.X86Proofs.mov_m8_r8_step s a [rex]
    (by simpa using hr.scanPrefix) (by simp)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) r am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg)
    (by rw [sc]; exact .inl rfl)
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low)
    (by rw [sc]; exact backed.writable guard)
  simp only [sc] at step
  refine ⟨g,_,step,rfl,rfl,advancePC a.ready _,rfl,rfl,?_,.memory "store"⟩
  rw [afterStep_store_external]
  apply Eq.trans (bus_write _ _ _)
  change (Write.store (am.addrAt s k) (((project s).reg (Form.operandReg rex r)).setWidth 8)).bus
    s.external = _
  rw [ea]; rfl

def dma32X (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form :=
  {Form.store32X rex r am with guard := fun x => Inside Dma (x.ea am (3+am.tail.length)) 4}

theorem dma32X_ok (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexNoWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    DmaVerified (dma32X rex r am) := by
  intro inst s h backed hc g _
  let k := 3+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Dma (am.addrAt s k) 4 := ea.symm ▸
    (show Inside Dma ((project s).ea am k) 4 from g)
  have len : (dma32X rex r am).bytes.length = k := by
    simp [dma32X,Form.store32X,k]; omega
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.mov_m_r_step s a [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    32 (.inr rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) r am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg)
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low)
    (by rw [sc]; exact backed.writable guard)
  simp only [sc] at step
  refine ⟨g,_,step,rfl,rfl,advancePC a.ready _,rfl,rfl,?_,.memory "store"⟩
  rw [afterStep_store_external]
  apply Eq.trans (bus_write _ _ _)
  change (Write.store (am.addrAt s k) (((project s).reg (Form.operandReg rex r)).setWidth 32)).bus
    s.external = _
  rw [ea]; rfl

def dma16X (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form where
  bytes := 0x66 :: rex :: 0x89 :: am.modrm r :: am.tail
  book := record (4+am.tail.length) .store (fun _ => false)
  guard x := Inside Dma (x.ea am (4+am.tail.length)) 2
  eval x _ :=
    let k := 4+am.tail.length
    let a := x.ea am k
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,x.flags,.store a ((x.reg (Form.operandReg rex r)).setWidth 16)⟩

theorem dma16X_ok (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexNoWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    DmaVerified (dma16X rex r am) := by
  intro inst s h backed hc g _
  let k := 4+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Dma (am.addrAt s k) 2 := ea.symm ▸
    (show Inside Dma ((project s).ea am k) 2 from g)
  have len : (dma16X rex r am).bytes.length = k := by
    simp [dma16X,k]; omega
  have sc := scanContext_66_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.mov_m16_r16_step s a [0x66,rex]
    (by simp [scanPrefix_66,hr.rexPrefix.scanPrefix]) (by simp)
    (by rw [sc]; exact hr.operand_size_osz s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) r am hv
    (by rw [sc]; exact (AddrContext.oszRex _ _ am hx hb).toSeg)
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low)
    (by rw [sc]; exact backed.writable guard)
  simp only [sc] at step
  refine ⟨g,_,step,rfl,rfl,advancePC a.ready _,rfl,rfl,?_,.memory "store"⟩
  rw [afterStep_store_external]
  apply Eq.trans (bus_write _ _ _)
  change (Write.store (am.addrAt s k) (((project s).reg (Form.operandReg rex r)).setWidth 16)).bus
    s.external = _
  rw [ea]; rfl

def dmaImm16X (rex : UInt8) (am : AddrMode) (v : BitVec 16) : Form where
  bytes := 0x66 :: rex :: 0xc7 :: am.modrm 0 :: (am.tail ++ immBytes 16 v)
  book := record (6+am.tail.length) .store (fun _ => false)
  guard x := Inside Dma (x.ea am (6+am.tail.length)) 2
  eval x _ :=
    let k := 6+am.tail.length
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,x.flags,.store (x.ea am k) (v.signExtend 16)⟩

theorem dmaImm16X_ok (rex : UInt8) (am : AddrMode) (v : BitVec 16)
    (hr : RexNoWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    DmaVerified (dmaImm16X rex am v) := by
  intro inst s h backed hc g _
  let k := 6+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Dma (am.addrAt s k) 2 := ea.symm ▸
    (show Inside Dma ((project s).ea am k) 2 from g)
  have len : (dmaImm16X rex am v).bytes.length = k := by
    simp [dmaImm16X,k]; omega
  have sc := scanContext_66_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.mov_m16_imm16_prefix_step s a [0x66,rex]
    (by simp [scanPrefix_66,hr.rexPrefix.scanPrefix]) (by simp)
    (by rw [sc]; exact hr.operand_size_osz s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) am hv
    (by rw [sc]; exact (AddrContext.oszRex _ _ am hx hb).toSeg) v
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low)
    (by rw [sc]; exact backed.writable guard)
  simp only [sc] at step
  refine ⟨g,_,step,rfl,rfl,advancePC a.ready _,rfl,rfl,?_,.memory "store"⟩
  rw [afterStep_store_external]
  apply Eq.trans (bus_write _ _ _)
  change (Write.store (am.addrAt s k) (v.signExtend 16)).bus s.external = _
  rw [ea]; rfl

end Kernel.Proofs.Direct.NetRun
