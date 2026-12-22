import Kernel.Proofs.MoveWide

namespace Kernel.Proofs.Direct.RandomRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

def load32X (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form where
  bytes := rex :: 0x8b :: am.modrm r :: am.tail
  book := record (3+am.tail.length) .load (fun _ => false)
  guard x := Inside Inputs (x.ea am (3+am.tail.length)) 4
  eval x _ :=
    let k := 3+am.tail.length
    let v := memLoad x.ram (x.ea am k) 32
    ⟨x.pc+BitVec.ofNat 64 k,x.put (Form.operandReg rex r) (v.setWidth 64),x.flags,.none⟩

theorem load32X_ok (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexNoWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (load32X rex r am) := by
  intro inst _ _ s h _ hc g
  let k := 3+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Inputs (am.addrAt s k) 4 := ea.symm ▸
    (show Inside Inputs ((project s).ea am k) 4 from g)
  have len : (load32X rex r am).bytes.length = k := by simp [load32X,k]; omega
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.mov_r_m_step_data s a [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    32 (.inr rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) r am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg)
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low)
    (by rw [sc]; exact h.readable guard)
  simp only [sc] at step
  refine ⟨trivial,_,step,rfl,rfl,advancePC a.ready _,?_,rfl,rfl,.memory "load"⟩
  have rd := BusMemory.load_ram s.external (am.addrAt s k) 32 guard.1
  change (project s).put (Form.operandReg rex r)
    ((memLoad s.external (am.addrAt s k) 32).setWidth 64) = _
  rw [rd,ea]; rfl

theorem load32X_local (rex r am) : Local (load32X rex r am) := by
  apply Form.local_of_mem
  intro x m h g
  have rd := h.load (a := x.ea am (3+am.tail.length)) (n := 32) g
  refine ⟨g,fun _ => ?_⟩
  change Effect.mk _ (x.put (Form.operandReg rex r)
    ((memLoad m (x.ea am (3+am.tail.length)) 32).setWidth 64)) x.flags .none = _
  rw [rd]; rfl

end Kernel.Proofs.Direct.RandomRun
