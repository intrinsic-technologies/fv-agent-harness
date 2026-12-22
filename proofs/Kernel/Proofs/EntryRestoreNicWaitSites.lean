import Kernel.Proofs.EntryRestoreStageRead
import Kernel.Proofs.DwordCompare
import Kernel.Proofs.NanoTimeGuard
import Kernel.Proofs.NicExecStop
import Kernel.Proofs.PrepCertExtra
import Kernel.Proofs.PrepParamsByteRegs
import Kernel.Proofs.DirectExtra
import X86Proofs.Instructions.And.Generated.RM.Step

namespace Kernel.Proofs.Direct.EntryRestore.Nic.Wait
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

irq_rule X86Proofs.and_r_m_step_data

def mask (r : BitVec 3) (am : AddrMode) : Form where
  bytes := 0x23 :: am.modrm r :: am.tail
  book := StageRead.book (2 + am.tail.length) 1
  guard x := Inside Inputs (x.ea am (2 + am.tail.length)) 4
  eval x q :=
    let k := 2 + am.tail.length
    let dst := gprNumber 0 0 r
    let out := andSpec (oracleBit (oracleSkip q.oracle 464)) ((x.reg dst).setWidth 32)
      (memLoad x.ram (x.ea am k) 32)
    ⟨x.pc + BitVec.ofNat 64 k, x.put dst (out.1.setWidth 64), out.2.store x.flags, .none⟩

theorem mask_ok (r : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) : Verified (mask r am) := by
  intro inst _ _ s h _ hc g
  let k := 2 + am.tail.length
  have ea := effective s am k
  have guard : Inside Inputs (am.addrAt s k) 4 := ea.symm ▸ g
  have len : (mask r am).bytes.length = k := by simp [mask,k]; omega
  have step := IRQ.Library.X86Proofs.and_r_m_step_data s h.armed [] (by simp) (by decide)
    32 (.inr rfl) rfl rfl rfl rfl r am hv (AddrContext.legacy s.DS am hx hb).toSeg
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low) (h.readable guard)
  have rd := BusMemory.load_ram s.external (am.addrAt s k) 32 guard.1
  refine ⟨trivial,_,step,rfl,?_,advancePC h.armed.ready _,?_,?_,rfl,.memory "load"⟩
  · simp only [fixedPart,afterStep,finishStep,writeOutputs,Operand.write,setFlags,
      afterFetches,beforeFetch,resetStepFields,clearStatusFlags_store,dataAccess]
  · let dst := gprNumber 0 0 r
    change (project s).put dst ((((project s).reg dst).setWidth 32 &&&
      memLoad s.external (am.addrAt s k) 32).setWidth 64) = _
    rw [rd,ea]
    rfl
  · let af := oracleBit (oracleSkip (oracleSkip s.oracle (464 * (k+1))) 464)
    change (andSpec af (((project s).reg (gprNumber 0 0 r)).setWidth 32)
      (memLoad s.external (am.addrAt s k) 32)).2.store s.RFLAGS = _
    rw [len,rd,ea]
    rfl

theorem mask_local (r am) : Local (mask r am) := by
  apply Form.local_of_mem
  intro x m h g
  have rd := h.load (a := x.ea am (2 + am.tail.length)) (n := 32) g
  refine ⟨g,fun _ => ?_⟩
  simp only [mask]
  erw [rd]
  rfl

theorem ip209c30 : Site 0x209c30 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip209c31 : Site 0x209c31 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209c34 : Site 0x209c34 (Form.pushX 0x41 0x57) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip209c36 : Site 0x209c36 (Form.pushX 0x41 0x56) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip209c38 : Site 0x209c38 (Form.pushX 0x41 0x55) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip209c3a : Site 0x209c3a (Form.pushX 0x41 0x54) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip209c3c : Site 0x209c3c (Form.push 0x53) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip209c3d : Site 0x209c3d (Form.subImm8 0x48 0xec 0x18) :=
  ⟨Form.subImm8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip209c41 : Site 0x209c41 (Form.store32 6 (.base 5 (.d8 0xd0))) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209c44 : Site 0x209c44 (Form.store32 7 (.base 5 (.d8 0xd4))) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209c47 : Site 0x209c47 (PrepCert.Form.xor32X 0x45 0xff) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip209c4f : Site 0x209c4f (Form.store64 0x48 0 (.base 5 (.d8 0xc8))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209c53 : Site 0x209c53 (Form.nop [0x66,0x66,0x66,0x66,0x2e] (.sib 0 (some 0) 0 (.d32 0))) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.nop_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209cea : Site 0x209cea (Form.cmp32 0xf9 0xff) :=
  ⟨Form.cmp32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip209ced : Site 0x209ced (Form.jcc 4 0x21) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209cef : Site 0x209cef (mask 1 (.base 5 (.d8 0xd4))) :=
  ⟨mask_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    mask_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209cf2 : Site 0x209cf2 (DwordCompare.regMem 1 (.base 5 (.d8 0xd0))) :=
  ⟨DwordCompare.regMem_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    DwordCompare.regMem_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209cf5 : Site 0x209cf5 (Form.jcc 5 0x29) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209cf7 : Site 0x209cf7 (Form.imm32 0xb9 1) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209cfc : Site 0x209cfc (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip209cfe : Site 0x209cfe (Form.imm32X 0x41 0xbc 1) :=
  ⟨Form.imm32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip209d04 : Site 0x209d04 (PrepCert.Form.testBytes 0xc0) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.testBytes_raw 0xc0 rfl (by decide) (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip209d06 : Site 0x209d06 (Form.jcc 5 0x35) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209d08 : Site 0x209d08 (Form.jmp8 0x48) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip209d10 : Site 0x209d10 (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip209d12 : Site 0x209d12 (Form.imm32 0xb9 1) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209d17 : Site 0x209d17 (PrepCert.Form.xor32X 0x45 0xe4) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip209d1a : Site 0x209d1a (PrepCert.Form.testBytes 0xc0) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.testBytes_raw 0xc0 rfl (by decide) (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip209d1c : Site 0x209d1c (Form.jcc 5 0x1f) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209d1e : Site 0x209d1e (Form.jmp8 0x32) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip209d52 : Site 0x209d52 (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip209d54 : Site 0x209d54 (Form.cmp32 0xf9 2) :=
  ⟨Form.cmp32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip209d57 : Site 0x209d57 (PrepMap.cmov32X 0x44 4 0xe0) :=
  ⟨PrepMap.cmov32X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip209d5b : Site 0x209d5b (PrepCert.Form.move32X 0x44 0xe0) :=
  ⟨PrepCert.Form.move32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip209d5e : Site 0x209d5e (Form.add8 0x48 0xc4 0x18) :=
  ⟨Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.add8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209d62 : Site 0x209d62 (Form.pop 0x5b) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip209d63 : Site 0x209d63 (Form.popX 0x41 0x5c) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209d65 : Site 0x209d65 (Form.popX 0x41 0x5d) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209d67 : Site 0x209d67 (Form.popX 0x41 0x5e) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209d69 : Site 0x209d69 (Form.popX 0x41 0x5f) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide), Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209d6b : Site 0x209d6b (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip209d6c : Site 0x209d6c (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.EntryRestore.Nic.Wait
