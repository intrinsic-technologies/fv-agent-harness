import Kernel.Proofs.ReadFamilyWord
import Kernel.Proofs.ByteMoves
import Kernel.Proofs.RandomRunLoad

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 250000

def Form.load32X (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form :=
  Form.zeroLoad (rex :: 0x8b :: am.modrm r :: am.tail) (3+am.tail.length)
    32 (Form.operandReg rex r) am

theorem Form.load32X_ok (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexNoWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (Form.load32X rex r am) :=
  RandomRun.load32X_ok rex r am hr hv hx hb

theorem Form.load32X_local (rex r am) : Local (Form.load32X rex r am) :=
  Form.zeroLoad_local _ _ _ _ _

def Form.read8X (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form :=
  Form.zeroLoad (rex :: 0x0f :: 0xb6 :: am.modrm r :: am.tail) (4+am.tail.length)
    8 (Form.operandReg rex r) am

theorem Form.read8X_ok (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexNoWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (Form.read8X rex r am) := by
  intro inst _ _ s h _ hc g
  let k := 4+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Inputs (am.addrAt s k) 1 := ea.symm ▸
    (show Inside Inputs ((project s).ea am k) 1 from g)
  have len : (Form.read8X rex r am).bytes.length = k := by
    simp [Form.read8X,Form.zeroLoad,k]; omega
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.movzx_r_m8_step_data s a [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    32 (.inr rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) r am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg)
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low)
    (by rw [sc]; exact h.readable guard)
  simp only [sc] at step
  refine ⟨trivial,_,step,rfl,rfl,advancePC a.ready _,?_,rfl,rfl,.memory "load"⟩
  have rd := BusMemory.load_ram s.external (am.addrAt s k) 8 guard.1
  change (project s).put (Form.operandReg rex r)
    ((memLoad s.external (am.addrAt s k) 8).setWidth 64) = _
  rw [rd,ea]; rfl

theorem Form.read8X_local (rex r am) : Local (Form.read8X rex r am) :=
  Form.zeroLoad_local _ _ _ _ _

end Kernel.Proofs.Direct
