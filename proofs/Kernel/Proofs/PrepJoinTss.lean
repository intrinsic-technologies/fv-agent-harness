import Kernel.Proofs.PrepJoinEarly
import Kernel.Proofs.PrepCertMemory
import Kernel.Proofs.NicExecForms

namespace Kernel.Proofs.Direct.PrepJoin.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.PrepRam
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def storeAx64 (d : BitVec 32) : Form where
  bytes := (PrepCert.Form.store64 0x48 0 (.abs none 0 d)).bytes
  book := record 8 .store (fun _ => false)
  guard := noGuard
  eval x _ := ⟨x.pc + 8,x.regs,x.flags,.store (d.signExtend 64) x.regs[0]⟩

theorem storeAx64_run {pc : Addr} (d : BitVec 32)
    (lo : 0x1201000 ≤ (d.signExtend 64).toNat)
    (hi : (d.signExtend 64).toNat + 8 ≤ 0x1204069)
    (code : Encoded pc (storeAx64 d).bytes) : Run pc (storeAx64 d) := by
  intro inst s h _ bank ip _
  let am : AddrMode := .abs none 0 d
  have hc : Encoded s.RIP (storeAx64 d).bytes := ip.symm ▸ code
  have hr : RexWPrefix (0x48 : UInt8).toBitVec := by unfold RexWPrefix; decide
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have len : (storeAx64 d).bytes.length = 3 + am.tail.length := by
    simp only [storeAx64,PrepCert.Form.store64,List.length_cons,am]
    omega
  have step := IRQ.Library.X86Proofs.mov_m_r_step s h.armed [0x48]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    64 (.inl rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) 0 am (by intro eq; cases eq)
    (by rw [sc]; exact (AddrContext.rex s.DS (0x48 : UInt8).toBitVec am rfl rfl).toSeg)
    (h.encodedAt hc) (by have low := h.low hc; rw [len] at low; exact low)
    (by rw [sc]; exact writable bank lo hi)
  simp only [sc] at step
  refine ⟨_,PrepCert.sampleAt s 8 0,step,rfl,rfl,PrepCert.advancePC h.armed.ready _,
    rfl,rfl,?_,.memory "store"⟩
  rw [afterStep_store_external]
  apply Eq.trans (PrepCert.ram_write _ _ _)
  change (Write.store (d.signExtend 64) ((Operand.reg 0 : Operand 64).read s)).ram s.external = _
  rw [Operand.read_reg64]
  rfl

def storeIst : Form where
  bytes := (PrepCert.Form.storeImm 0x48 (.abs none 0 0x120202c) 0x1209000).bytes
  book := record 12 .store (fun _ => false)
  guard := noGuard
  eval x _ := ⟨x.pc + 12,x.regs,x.flags,.store 0x120202c (0x1209000#64)⟩

theorem storeIst_run : Run 0x200227 storeIst := by
  intro inst s h _ bank ip _
  have hc : Encoded s.RIP storeIst.bytes := by rw [ip]; decide +kernel
  have hw : DataWritable s 0x120202c 8 := writable bank (by decide) (by decide)
  have step := IRQ.Library.X86Proofs.mov_m64_imm32_step s h.armed 0x48
    (by unfold RexWPrefix; decide) (.abs none 0 0x120202c) (by intro eq; cases eq)
    rfl rfl 0x1209000 (h.encodedAt hc) (h.low hc) hw
  refine ⟨_,PrepCert.sampleAt s 12 0,step,rfl,rfl,PrepCert.advancePC h.armed.ready _,
    rfl,rfl,?_,.memory "store"⟩
  rw [afterStep_store_external]
  exact PrepCert.ram_write s.external 0x120202c (0x1209000#64)

def storeIoBase : Form where
  bytes := (Form.legacyStoreImm16 (.abs none 0 0x1202066) 0x68).bytes
  book := record 10 .store (fun _ => false)
  guard := noGuard
  eval x _ := ⟨x.pc + 10,x.regs,x.flags,.store 0x1202066 (0x68#16)⟩

theorem storeIoBase_run : Run 0x200233 storeIoBase := by
  intro inst s h _ bank ip _
  have hc : Encoded s.RIP storeIoBase.bytes := by rw [ip]; decide +kernel
  have hw : DataWritable s 0x1202066 2 := writable bank (by decide) (by decide)
  have step := IRQ.Library.X86Proofs.mov_m16_imm16_step s h.armed
    (.abs none 0 0x1202066) (by intro eq; cases eq) rfl rfl 0x68 (h.encodedAt hc) (h.low hc) hw
  refine ⟨_,PrepCert.sampleAt s 10 0,step,rfl,rfl,PrepCert.advancePC h.armed.ready _,
    rfl,rfl,?_,.memory "store"⟩
  rw [afterStep_store_external]
  exact PrepCert.ram_write s.external 0x1202066 (0x68#16)

local macro "tss_store " run:term:max " size " n:num : tactic =>
  `(tactic| exact ⟨$run,by decide,⟨$n,.store,fun _ => false,rfl⟩,fun _ _ _ _ => rfl,
    fun _ _ => rfl,local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),fun _ _ => rfl⟩)

theorem ip200210 : Site 0x200210 (storeAx64 0x1202004) := by
  tss_store (storeAx64_run _ (by decide) (by decide) (by decide +kernel)) size 8

theorem ip20021f : Site 0x20021f (storeAx64 0x1202024) := by
  tss_store (storeAx64_run _ (by decide) (by decide) (by decide +kernel)) size 8

theorem ip200227 : Site 0x200227 storeIst := by tss_store storeIst_run size 12
theorem ip200233 : Site 0x200233 storeIoBase := by tss_store storeIoBase_run size 10

end Kernel.Proofs.Direct.PrepJoin.Early
