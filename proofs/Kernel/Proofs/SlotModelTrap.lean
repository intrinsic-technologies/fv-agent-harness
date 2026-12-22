import Kernel.Proofs.SlotModelTrapCert
import Kernel.Proofs.FsRecoveryTest
import Kernel.Proofs.PrepMapCompare
import X86Proofs.Instructions.And.Generated.MImm32.Step

namespace Kernel.Proofs.Direct.SlotModel.Trap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem
  Kernel.Proofs.Direct.SlotModel.LeafMem
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 7500000

irq_rule X86Proofs.and_m_imm32_step

namespace Form
export Kernel.Proofs.Direct.Form (operandReg)

def push (op : UInt8) : Form where
  bytes := [op]
  book := record 1 .push (fun _ => false)
  guard x := Inside Workspace (x.sp - 8) 8
  eval x _ := ⟨x.pc+1,x.put 4 (x.sp-8),x.flags,.store (x.sp-8) (x.reg (shortReg op))⟩

def pop (op : UInt8) : Form where
  bytes := [op]
  book := record 1 .load (fun _ => false)
  guard x := Inside Inputs x.sp 8
  eval x _ := ⟨x.pc+1,Vector.set (x.put 4 (x.sp+8)) (gprIndex (shortReg op)) (memLoad x.ram x.sp 64),
    x.flags,.none⟩

def load64 (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form where
  bytes := rex :: 0x8b :: am.modrm r :: am.tail
  book := record (3+am.tail.length) .load (fun _ => false)
  guard x := Inside Inputs (x.ea am (3+am.tail.length)) 8
  eval x _ :=
    let k := 3+am.tail.length
    let a := x.ea am k
    ⟨x.pc+BitVec.ofNat 64 k,x.put (operandReg rex r) (memLoad x.ram a 64),x.flags,.none⟩

def cmpMem8 (rex : UInt8) (am : AddrMode) (v : BitVec 8) : Form where
  bytes := rex :: 0x83 :: am.modrm 7 :: (am.tail ++ immBytes 8 v)
  book := record (4+am.tail.length) .load (fun _ => false)
  guard x := Inside Inputs (x.ea am (4+am.tail.length)) 8
  eval x _ :=
    let k := 4+am.tail.length
    let a := x.ea am k
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,(cmpSpec (memLoad x.ram a 64) (v.signExtend 64)).store x.flags,.none⟩

end Form

trap_rule Form.push_ok
trap_rule Form.push_local
trap_rule Form.pop_ok
trap_rule Form.pop_local
trap_rule Form.load64_ok
trap_rule Form.load64_local
trap_rule Form.cmpMem8_ok
trap_rule Form.cmpMem8_local

namespace Form

def test8 (pre : List UInt8) (am : AddrMode) (v : UInt8) : Form where
  bytes := pre ++ 0xf6 :: am.modrm 0 :: (am.tail ++ [v])
  book s :=
    let t := record (pre.length+3+am.tail.length) .load (fun _ => false) s
    {t with oracle := oracleSkip t.oracle 1}
  guard x := Inside Inputs (x.ea am (pre.length+3+am.tail.length)) 1
  eval x sample :=
    let k := pre.length+3+am.tail.length
    let b := memLoad x.ram (x.ea am k) 8
    let f := testSpec (oracleBit (oracleSkip sample.oracle 464)) b v.toBitVec
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,f.store x.flags,.none⟩

theorem test8_local (pre am v) : Local (test8 pre am v) := by
  apply local_of_mem
  intro x m fr g
  refine ⟨g,fun sample => ?_⟩
  let k := pre.length+3+am.tail.length
  have rd := fr.load (a := x.ea am k) (n := 8) g
  let f := fun b => testSpec (oracleBit (oracleSkip sample.oracle 464)) b v.toBitVec
  change Effect.mk (x.pc + BitVec.ofNat 64 k) x.regs
    ((f (memLoad m (x.ea am k) 8)).store x.flags) .none = _
  rw [rd]; rfl

private theorem test_checked (pre : List UInt8) (am : AddrMode) (v : UInt8)
    (raw : ∀ [Bindings] (s : BusCpu), IRQ.Armed s →
      BytesAt s s.RIP (test8 pre am v).bytes →
      let k := pre.length+3+am.tail.length
      s.RIP.toNat + k ≤ memoryLimit Uart.Bus →
      DataReadable s (am.addrAt s k) 1 →
      X86.Machine.step s = some (.next (afterStep s k fun t =>
        writeFlagsOutputs (dataAccess t "load")
          (testSpec (oracleBit (dataAccess t "load").oracle)
            ((Operand.mem (am.addrAt s k) : Operand 8).read t) v.toBitVec) 1
          (BitVec.add s.RIP (BitVec.ofNat 64 k))))) :
    Verified (test8 pre am v) := by
  intro inst tick _ s h _ hc g
  let k := pre.length+3+am.tail.length
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Inputs (am.addrAt s k) 1 := ea.symm ▸
    (show Inside Inputs ((project s).ea am k) 1 from g)
  have rd := BusMemory.load_ram s.external (am.addrAt s k) 8 guard.1
  have len : (test8 pre am v).bytes.length = k := by simp [test8,k]; omega
  have step := raw s h.armed (encodedAt h hc)
    (by have low := hc.low; rw [len] at low; exact low) (h.readable guard)
  let flags (t : BusCpu) := testSpec (oracleBit (dataAccess t "load").oracle)
    ((Operand.mem (am.addrAt s k) : Operand 8).read t) v.toBitVec
  refine ⟨trivial,_,step,rfl,
    fixedPart_afterStep_loadFlags s k flags 1 (BitVec.add s.RIP (BitVec.ofNat 64 k)),
    advancePC h.armed.ready _,rfl,?_,rfl,.memory "load"⟩
  change (testSpec (oracleBit (oracleSkip (sampleAt s k tick).oracle 464))
    (memLoad s.external (am.addrAt s k) 8) v.toBitVec).store s.RFLAGS = _
  rw [rd,ea,len]; rfl

theorem test8_ok (am : AddrMode) (v : UInt8) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) : Verified (test8 [] am v) := by
  apply test_checked
  intro _ s h hc k low rd
  have step := IRQ.Library.X86Proofs.test_m8_imm8_step s h [] (by simp) (by decide)
    rfl rfl rfl am hv (AddrContext.legacy s.DS am hx hb).toSeg v hc low rd
  simp only [BitVec.signExtend_eq] at step
  exact step

def cmpMem64Reg (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form where
  bytes := rex :: 0x39 :: am.modrm r :: am.tail
  book := record (3+am.tail.length) .load (fun _ => false)
  guard x := Inside Inputs (x.ea am (3+am.tail.length)) 8
  eval x _ :=
    let k := 3+am.tail.length
    let a := x.ea am k
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,(cmpSpec (memLoad x.ram a 64) (x.reg (operandReg rex r))).store x.flags,.none⟩

theorem cmpMem64Reg_ok (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (cmpMem64Reg rex r am) := by
  intro inst _ _ s h _ hc g
  let k := 3+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Inputs (am.addrAt s k) 8 := ea.symm ▸
    (show Inside Inputs ((project s).ea am k) 8 from g)
  have len : (cmpMem64Reg rex r am).bytes.length = k := by
    simp [cmpMem64Reg,k]; omega
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.cmp_m_r_step s a [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    64 (.inl rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) r am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg)
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low)
    (by rw [sc]; exact h.readable guard)
  simp only [sc,Operand.read_reg64] at step
  refine ⟨trivial,_,step,rfl,?_,advancePC a.ready _,rfl,?_,rfl,.memory "load"⟩
  · simp only [fixedPart,afterStep,finishStep,writeFlagsOutputs,setFlags,afterFetches,
      beforeFetch,resetStepFields,clearStatusFlags_store,dataAccess]
  · have rd := BusMemory.load_ram s.external (am.addrAt s k) 64 guard.1
    change (cmpSpec (memLoad s.external (am.addrAt s k) 64) ((project s).reg (operandReg rex r))).store s.RFLAGS = _
    rw [rd,ea]; rfl

theorem cmpMem64Reg_local (rex r am) : Local (cmpMem64Reg rex r am) := by
  apply local_of_mem
  intro x m h g
  have rd := h.load (a := x.ea am (3+am.tail.length)) (n := 64) g
  refine ⟨g,fun _ => ?_⟩
  simp only [cmpMem64Reg]
  erw [rd]; rfl

def andMem64Imm32 (rex : UInt8) (am : AddrMode) (v : BitVec 32) : Form where
  bytes := rex :: 0x81 :: am.modrm 4 :: (am.tail ++ immBytes 32 v)
  book := record (7+am.tail.length) (.rmw 1) (fun _ => false)
  guard x := Inside Workspace (x.ea am (7+am.tail.length)) 8
  eval x q :=
    let k := 7+am.tail.length
    let a := x.ea am k
    let out := andSpec (oracleBit (oracleSkip q.oracle 464)) (memLoad x.ram a 64)
      (v.signExtend 64)
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,out.2.store x.flags,.store a out.1⟩

theorem andMem64Imm32_ok (rex : UInt8) (am : AddrMode) (v : BitVec 32)
    (hr : RexWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (andMem64Imm32 rex am v) := by
  intro inst _ _ s h _ hc g
  let k := 7+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Workspace (am.addrAt s k) 8 := ea.symm ▸
    (show Inside Workspace ((project s).ea am k) 8 from g)
  have len : (andMem64Imm32 rex am v).bytes.length = k := by
    simp [andMem64Imm32,k]; omega
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.and_m_imm32_step s a [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    64 (.inl rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg) v
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low)
    (by rw [sc]; exact h.writable guard)
    (by rw [sc]; exact (h.writable guard).mem)
  simp only [sc] at step
  let addr := am.addrAt s k
  let out := fun t : BusCpu => andSpec (oracleBit (dataAccess t "load").oracle)
    ((Operand.mem addr : Operand 64).read t) (v.signExtend 64)
  refine ⟨g,_,step,rfl,fixedPart_afterStep_rmw s k addr out 1 _,advancePC a.ready _,rfl,?_,?_,.rmw⟩
  · have rd := BusMemory.load_ram s.external (am.addrAt s k) 64 guard.1
    let Q := oracleBit (oracleSkip (oracleSkip s.oracle (464 * (k + 1))) 464)
    change (andSpec Q (memLoad s.external (am.addrAt s k) 64)
      (v.signExtend 64)).2.store s.RFLAGS = _
    rw [rd,ea,len]; rfl
  · refine Eq.trans (afterStep_rmw_external s k addr out 1 _) ?_
    apply Eq.trans (bus_write _ _ _)
    have rd := BusMemory.load_ram s.external (am.addrAt s k) 64 guard.1
    let Q := oracleBit (oracleSkip (oracleSkip s.oracle (464 * (k + 1))) 464)
    change (Write.store (am.addrAt s k) (andSpec Q (memLoad s.external (am.addrAt s k) 64)
      (v.signExtend 64)).1).bus s.external = _
    rw [rd,ea,len]; rfl

theorem andMem64Imm32_local (rex am v) : Local (andMem64Imm32 rex am v) := by
  apply local_of_mem
  intro x m h g
  have guard : Inside Workspace (x.ea am (7+am.tail.length)) 8 := g
  have rd := h.load (a := x.ea am (7+am.tail.length)) (n := 64) (guard.mono fun _ => Workspace.input)
  refine ⟨g,fun _ => ?_⟩
  simp only [andMem64Imm32]
  erw [rd]; rfl

end Form

theorem ip207200 : Site 0x207200 (Form.cmpMem64Reg 0x48 0 (.sib 4 none 0 (.d8 8))) :=
  ⟨Form.cmpMem64Reg_ok _ _ _ (by unfold RexWPrefix; decide)
    (by unfold AddrMode.Valid; decide) rfl rfl, Form.cmpMem64Reg_local _ _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip20720b : Site 0x20720b (Form.cmpMem8 0x48 (.sib 4 none 0 (.d8 16)) 8) :=
  ⟨Form.cmpMem8_ok _ _ _ (by unfold RexWPrefix; decide)
    (by unfold AddrMode.Valid; decide) rfl rfl, Form.cmpMem8_local _ _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip207217 : Site 0x207217 (Form.andMem64Imm32 0x48 (.sib 4 none 0 (.d8 24)) 0xfffffcff) :=
  ⟨Form.andMem64Imm32_ok _ _ _ (by unfold RexWPrefix; decide)
    (by unfold AddrMode.Valid; decide) rfl rfl, Form.andMem64Imm32_local _ _ _,
    by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.Trap
