import Kernel.Proofs.MoveWide
import X86Proofs.Instructions.Cmp.Generated.MImm8.Step
import X86Proofs.Instructions.Or.Generated.MR.Step
import X86Proofs.Program.ReadWrite.Rmw

namespace Kernel.Proofs.Direct.Form
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8400000

irq_rule X86Proofs.cmp_m_imm8_step
irq_rule X86Proofs.or_m_r_step

def cmpMem8 (rex : UInt8) (am : AddrMode) (v : BitVec 8) : Form where
  bytes := rex :: 0x83 :: am.modrm 7 :: (am.tail ++ immBytes 8 v)
  book := record (4+am.tail.length) .load (fun _ => false)
  guard x := Inside Inputs (x.ea am (4+am.tail.length)) 8
  eval x _ :=
    let k := 4+am.tail.length
    let a := x.ea am k
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,(cmpSpec (memLoad x.ram a 64) (v.signExtend 64)).store x.flags,.none⟩

theorem cmpMem8_ok (rex : UInt8) (am : AddrMode) (v : BitVec 8)
    (hr : RexWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (cmpMem8 rex am v) := by
  intro inst _ _ s h _ hc g
  let k := 4+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Inputs (am.addrAt s k) 8 := ea.symm ▸
    (show Inside Inputs ((project s).ea am k) 8 from g)
  have len : (cmpMem8 rex am v).bytes.length = k := by
    simp [cmpMem8,k]; omega
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.cmp_m_imm8_step s a [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    64 (.inl rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg) v
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low)
    (by rw [sc]; exact h.readable guard)
  simp only [sc] at step
  refine ⟨trivial,_,step,rfl,?_,advancePC a.ready _,rfl,?_,rfl,.memory "load"⟩
  · simp only [fixedPart,afterStep,finishStep,writeFlagsOutputs,setFlags,afterFetches,
      beforeFetch,resetStepFields,clearStatusFlags_store,dataAccess]
  · have rd := BusMemory.load_ram s.external (am.addrAt s k) 64 guard.1
    change (cmpSpec (memLoad s.external (am.addrAt s k) 64) (v.signExtend 64)).store s.RFLAGS = _
    rw [rd,ea]; rfl

theorem cmpMem8_local (rex am v) : Local (cmpMem8 rex am v) := by
  apply local_of_mem
  intro x m h g
  have rd := h.load (a := x.ea am (4+am.tail.length)) (n := 64) g
  refine ⟨g,fun _ => ?_⟩
  simp only [cmpMem8]
  erw [rd]

def orMem64 (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form where
  bytes := rex :: 0x09 :: am.modrm r :: am.tail
  book := record (3+am.tail.length) (.rmw 1) (fun _ => false)
  guard x := Inside Workspace (x.ea am (3+am.tail.length)) 8
  eval x q :=
    let k := 3+am.tail.length
    let a := x.ea am k
    let out := orSpec (oracleBit (oracleSkip q.oracle 464)) (memLoad x.ram a 64)
      (x.reg (operandReg rex r))
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,out.2.store x.flags,.store a out.1⟩

theorem orMem64_ok (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (orMem64 rex r am) := by
  intro inst _ _ s h _ hc g
  let k := 3+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Workspace (am.addrAt s k) 8 := ea.symm ▸
    (show Inside Workspace ((project s).ea am k) 8 from g)
  have len : (orMem64 rex r am).bytes.length = k := by
    simp [orMem64,k]; omega
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.or_m_r_step s a [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    64 (.inl rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) r am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg)
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low)
    (by rw [sc]; exact h.writable guard)
    (by rw [sc]; exact (h.writable guard).mem)
  simp only [sc] at step
  let addr := am.addrAt s k
  let out := fun t : BusCpu => orSpec (oracleBit (dataAccess t "load").oracle)
    ((Operand.mem addr : Operand 64).read t) ((Operand.reg (operandReg rex r) : Operand 64).read t)
  refine ⟨g,_,step,rfl,fixedPart_afterStep_rmw s k addr out 1 _,advancePC a.ready _,rfl,?_,?_,.rmw⟩
  · have rd := BusMemory.load_ram s.external (am.addrAt s k) 64 guard.1
    let Q := oracleBit (oracleSkip (oracleSkip s.oracle (464 * (k + 1))) 464)
    change (orSpec Q (memLoad s.external (am.addrAt s k) 64)
      ((Operand.reg (operandReg rex r) : Operand 64).read s)).2.store s.RFLAGS = _
    rw [rd,ea,Operand.read_reg64,len]; rfl
  · refine Eq.trans (afterStep_rmw_external s k addr out 1 _) ?_
    apply Eq.trans (bus_write _ _ _)
    have rd := BusMemory.load_ram s.external (am.addrAt s k) 64 guard.1
    let Q := oracleBit (oracleSkip (oracleSkip s.oracle (464 * (k + 1))) 464)
    change (Write.store (am.addrAt s k) (orSpec Q (memLoad s.external (am.addrAt s k) 64)
      ((Operand.reg (operandReg rex r) : Operand 64).read s)).1).bus s.external = _
    rw [rd,ea,Operand.read_reg64,len]; rfl

theorem orMem64_local (rex r am) : Local (orMem64 rex r am) := by
  apply local_of_mem
  intro x m h g
  have guard : Inside Workspace (x.ea am (3+am.tail.length)) 8 := g
  have rd := h.load (a := x.ea am (3+am.tail.length)) (n := 64) (guard.mono fun _ => .inl)
  refine ⟨g,fun _ => ?_⟩
  simp only [orMem64]
  erw [rd]; rfl

end Kernel.Proofs.Direct.Form
