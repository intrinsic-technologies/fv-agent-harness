import Kernel.Proofs.IngressRunLoad
import Kernel.Proofs.NicAdminLoad

namespace Kernel.Proofs.Direct.IngressFilter.AdminRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Machine.Hardware Schedule.SlotMem SlotModel.LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def read64X (p : Addr) (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form :=
  fetch p (rex :: 0x8b :: am.modrm r :: am.tail) (3+am.tail.length) 64
    (Form.operandReg rex r) am

theorem read64X_ok (p : Addr) (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    SlotModel.HighCert.Verified (read64X p rex r am) := by
  intro inst _ _ s h _ hc g
  let k := 3+am.tail.length
  have a := h.toCpuInput.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Low s.external.ram (am.addrAt s k) p 8 := ea.symm ▸
    (show Low s.external.ram ((project s).ea am k) p 8 from g)
  have rd := BusMemory.load_ram s.external (am.addrAt s k) 64 (by rw [guard.eq]; exact guard.bounds.1)
  have len : (read64X p rex r am).bytes.length = k := by
    simp [read64X,fetch,k]; omega
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.mov_r_m_step_data s a [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    64 (.inl rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) r am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg)
    (SlotModel.encodedAt h.toCpuInput hc) (by have low := hc.low; rw [len] at low; exact low)
    (by rw [sc]; exact guard.data (s := s))
  simp only [sc] at step
  refine ⟨trivial,_,step,rfl,rfl,advancePC a.ready _,?_,rfl,rfl,.memory "load"⟩
  let r' := Form.operandReg rex r
  change Vector.set s.GPR (gprIndex r')
    (mergeGPR 64 (memLoad s.external (am.addrAt s k) 64) s.GPR[gprIndex r']) = _
  rw [rd,guard.eq,mergeGPR_64]
  change (project s).put r' (memLoad s.external.ram p 64) =
    (project s).put r' ((memLoad s.external.ram p 64).setWidth 64)
  rw [BitVec.setWidth_eq]

end Kernel.Proofs.Direct.IngressFilter.AdminRead
