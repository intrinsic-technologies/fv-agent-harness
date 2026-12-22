import Kernel.Proofs.DirectRegs
import X86Proofs.Instructions.Test.Generated.M8Imm8.Step
import X86Proofs.Program.ReadWrite.LoadFlags

namespace Kernel.Proofs.Direct.FsRecovery.Form16
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

irq_rule X86Proofs.test_m8_imm8_step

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
  apply Form.local_of_mem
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

theorem test8X_ok (rex : UInt8) (am : AddrMode) (v : UInt8)
    (hr : RexPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (test8 [rex] am v) := by
  apply test_checked
  intro _ s h hc k low rd
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr
  have step := IRQ.Library.X86Proofs.test_m8_imm8_step s h [rex]
    (by simpa using hr.scanPrefix) (by simp)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg) v hc low
    (by rw [sc]; exact rd)
  simp only [sc, BitVec.signExtend_eq] at step
  exact step

theorem ip208644 : Site 0x208644 (test8 [] (.sib 6 (some 0) 2 (.d32 0x30a)) 2) :=
  ⟨test8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    test8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202329 : Site 0x202329 (test8 [0x42] (.sib 3 (some 14) 2 (.d32 0x30a)) 3) :=
  ⟨test8X_ok _ _ _ (by unfold RexPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    test8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.FsRecovery.Form16
