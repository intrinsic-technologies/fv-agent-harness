import Kernel.Proofs.EgressRunLimits
import Kernel.Proofs.PrepMapCompare
import Kernel.Proofs.PrepParamsBranches
import Kernel.Proofs.PrepParamsByteRegs

namespace Kernel.Proofs.Direct.EgressRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def limitCmp (rex : UInt8) (r : BitVec 3) (am : AddrMode) (a v : Addr) : Form where
  bytes := rex :: 0x3b :: am.modrm r :: am.tail
  book := record (3+am.tail.length) .load (fun _ => false)
  guard x := x.ea am (3+am.tail.length) = a
  eval x _ := ⟨x.pc+BitVec.ofNat 64 (3+am.tail.length),x.regs,
    (cmpSpec (x.reg (Form.operandReg rex r)) v).store x.flags,.none⟩

theorem limitCmp_ok (rex : UInt8) (r : BitVec 3) (am : AddrMode) {a v : Addr}
    (lit : Literal a v) (hr : RexWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (limitCmp rex r am a v) := by
  intro inst _ _ s h _ hc g
  let k := 3+am.tail.length
  have ea : am.addrAt s k = a := (effective s am k).trans g
  obtain ⟨safe,read⟩ := lit.read h
  have len : (limitCmp rex r am a v).bytes.length = k := by
    simp [limitCmp,k]; omega
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.cmp_r_m_step_data s h.armed [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    64 (.inl rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) r am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg)
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low)
    (by rw [sc]; exact ea.symm ▸ safe)
  simp only [sc,Operand.read_reg64] at step
  refine ⟨trivial,_,step,rfl,?_,advancePC h.armed.ready _,rfl,?_,rfl,.memory "load"⟩
  · simp only [fixedPart,afterStep,finishStep,writeFlagsOutputs,setFlags,afterFetches,
      beforeFetch,resetStepFields,clearStatusFlags_store,dataAccess]
  · change (cmpSpec ((project s).reg (Form.operandReg rex r))
      (memLoad s.external (am.addrAt s k) 64)).store s.RFLAGS = _
    rw [ea,read]
    rfl

theorem ip207802 : Site 0x207802 (limitCmp 0x48 2 (.rip 0x4b9f) 0x20c3a8 1048576) :=
  ⟨limitCmp_ok _ _ _ frames_limit (by unfold RexWPrefix; decide)
    (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem test_setb (old : Addr) (c af : Bool) :
    let v := (mergeGPR 8 (setccSpec c) old).setWidth 8
    condHolds 5 (testSpec af v v) = c := by
  dsimp only
  rw [PrepParams.low_byte]
  cases c <;> rfl

theorem charge_bounds (frames bytes len : Addr)
    (space : condHolds 3 (cmpSpec frames 1048576) = false)
    (borrow : condHolds 2 (subSpec 1073741824 bytes).2 = false)
    (room : condHolds 2 (cmpSpec (1073741824 - bytes) len) = false) :
    (frames + 1).toNat = frames.toNat + 1 ∧
    (bytes + len).toNat = bytes.toNat + len.toNat ∧
    (frames + 1).toNat ≤ 1048576 ∧ (bytes + len).toNat ≤ 1073741824 := by
  rw [PrepParams.cmp_jae,decide_eq_false_iff_not] at space
  change decide (1073741824 < bytes.toNat) = false at borrow
  rw [decide_eq_false_iff_not,Nat.not_lt] at borrow
  rw [PrepParams.cmp_jb,decide_eq_false_iff_not,
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr borrow)] at room
  change ¬ 1048576 ≤ frames.toNat at space
  change ¬ 1073741824 - bytes.toNat < len.toNat at room
  rw [BitVec.toNat_add,BitVec.toNat_add,show (1 : Addr).toNat = 1 from rfl]
  omega

end Kernel.Proofs.Direct.EgressRun
