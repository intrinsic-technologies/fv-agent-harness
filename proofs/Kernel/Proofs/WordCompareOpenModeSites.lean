import Kernel.Proofs.WordCompareOpenTailSites
import Kernel.Proofs.UserMapRunSlotVaSites
import Kernel.Proofs.PrepPciRegs

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000

slot_rule PrepPci.cmpEax_ok

namespace FsRun.Open

def maskX (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form where
  bytes := rex :: 0x23 :: am.modrm r :: am.tail
  book := Direct.EntryRestore.StageRead.book (3 + am.tail.length) 1
  guard x := Inside Inputs (x.ea am (3 + am.tail.length)) 4
  eval x q :=
    let k := 3 + am.tail.length
    let dst := Form.operandReg rex r
    let out := andSpec (oracleBit (oracleSkip q.oracle 464)) ((x.reg dst).setWidth 32)
      (memLoad x.ram (x.ea am k) 32)
    ⟨x.pc + BitVec.ofNat 64 k, x.put dst (out.1.setWidth 64), out.2.store x.flags, .none⟩

theorem maskX_ok (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexNoWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) : Verified (maskX rex r am) := by
  intro inst _ _ s h _ hc g
  let k := 3 + am.tail.length
  have ea := effective s am k
  have guard : Inside Inputs (am.addrAt s k) 4 := ea.symm ▸ g
  have len : (maskX rex r am).bytes.length = k := by simp [maskX,k]; omega
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.and_r_m_step_data s h.armed [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    32 (.inr rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) r am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg)
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low)
    (by rw [sc]; exact h.readable guard)
  simp only [sc] at step
  have rd := BusMemory.load_ram s.external (am.addrAt s k) 32 guard.1
  refine ⟨trivial,_,step,rfl,?_,advancePC h.armed.ready _,?_,?_,rfl,.memory "load"⟩
  · simp only [fixedPart,afterStep,finishStep,writeOutputs,Operand.write,setFlags,
      afterFetches,beforeFetch,resetStepFields,clearStatusFlags_store,dataAccess]
  · let dst := Form.operandReg rex r
    change (project s).put dst ((((project s).reg dst).setWidth 32 &&&
      memLoad s.external (am.addrAt s k) 32).setWidth 64) = _
    rw [rd,ea]
    rfl
  · let af := oracleBit (oracleSkip (oracleSkip s.oracle (464 * (k+1))) 464)
    change (andSpec af (((project s).reg (Form.operandReg rex r)).setWidth 32)
      (memLoad s.external (am.addrAt s k) 32)).2.store s.RFLAGS = _
    rw [len,rd,ea]
    rfl

theorem maskX_local (rex r am) : Local (maskX rex r am) := by
  apply Form.local_of_mem
  intro x m h g
  have rd := h.load (a := x.ea am (3 + am.tail.length)) (n := 32) g
  refine ⟨g,fun _ => ?_⟩
  simp only [maskX]
  erw [rd]
  rfl

theorem ip203d0f : Site 0x203d0f (Form.imm32 0xb8 0xf000) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203d14 : Site 0x203d14 (Direct.EntryRestore.Nic.Wait.mask 0 (.base 1 (.d32 0x222af0))) :=
  ⟨EntryRestore.Nic.Wait.mask_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.EntryRestore.Nic.Wait.mask_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip203d1a : Site 0x203d1a (Direct.PrepPci.cmpEax 0x4000) :=
  ⟨PrepPci.cmpEax_ok _,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip203e3c : Site 0x203e3c (Form.store64 0x48 2 (.base 5 (.d8 0xc8))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203e40 : Site 0x203e40 (Direct.RandomRun.load32X 0x44 7 (.base 5 (.d8 0xd4))) :=
  ⟨RandomRun.load32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.RandomRun.load32X_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip203e44 : Site 0x203e44 (Form.mulImm32 0x4d 0xe7 0x2068) :=
  ⟨Form.mulImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203e4b : Site 0x203e4b (Form.imm32 0xb8 0xf000) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203e50 : Site 0x203e50 (maskX 0x41 0 (.sib 12 none 0 (.d32 0x222af0))) :=
  ⟨maskX_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    maskX_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip203e58 : Site 0x203e58 (Form.xor32 0xff) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip203e5a : Site 0x203e5a (Direct.PrepPci.cmpEax 0x4000) :=
  ⟨PrepPci.cmpEax_ok _,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip203e5f : Site 0x203e5f (Direct.PrepCert.Form.setByteX 0x40 4 0xc7) :=
  ⟨PrepParams.RegStep.direct (Direct.PrepCert.Form.setByteX_raw _ _ _ (by unfold RexPrefix; decide) rfl),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip203e63 : Site 0x203e63 (Form.inc32 0xc7) :=
  ⟨Form.inc32_ok _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203e65 : Site 0x203e65 (Form.move32 0xda) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203e67 : Site 0x203e67 (Direct.PrepMemory.andImm32 0xe2 0x403) :=
  ⟨PrepMemory.andImm32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip203e6d : Site 0x203e6d (Direct.PrepCert.Form.move32X 0x44 0xfe) :=
  ⟨PrepCert.Form.move32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip203e70 : Site 0x203e70 (Form.call 0xffffe2eb) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

end FsRun.Open
end Kernel.Proofs.Direct.SlotModel
