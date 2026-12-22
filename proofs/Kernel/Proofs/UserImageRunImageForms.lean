import Kernel.Proofs.UserImageRunImageSites
import Kernel.Proofs.UserMapRunMul32
import Kernel.Proofs.PrepCertExtra
import Kernel.Proofs.PrepMapCompare

namespace Kernel.Proofs.Direct.UserImage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

def regMem64 (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form where
  bytes := rex :: 0x3b :: am.modrm r :: am.tail
  book := record (3+am.tail.length) .load (fun _ => false)
  guard x := Inside Inputs (x.ea am (3+am.tail.length)) 8
  eval x _ :=
    let k := 3+am.tail.length
    let v := memLoad x.ram (x.ea am k) 64
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,
      (cmpSpec (x.reg (Form.operandReg rex r)) v).store x.flags,.none⟩

theorem regMem64_ok (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (regMem64 rex r am) := by
  intro inst _ _ s h _ hc g
  let k := 3+am.tail.length
  have ea := effective s am k
  have guard : Inside Inputs (am.addrAt s k) 8 := ea.symm ▸
    (show Inside Inputs ((project s).ea am k) 8 from g)
  have len : (regMem64 rex r am).bytes.length = k := by simp [regMem64,k]; omega
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.cmp_r_m_step_data s h.armed [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    64 (.inl rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) r am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg)
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low)
    (by rw [sc]; exact h.readable guard)
  simp only [sc,Operand.read_reg64] at step
  let out := fun t : BusCpu => cmpSpec t.GPR[gprIndex (Form.operandReg rex r)]
    (memLoad t.external (am.addrAt s k) 64)
  refine ⟨trivial,_,step,rfl,fixedPart_afterStep_loadFlags s k out 0
    (BitVec.add s.RIP (BitVec.ofNat 64 k)),advancePC h.armed.ready _,rfl,?_,rfl,.memory "load"⟩
  change (out s).store s.RFLAGS = _
  unfold out
  rw [BusMemory.load_ram s.external (am.addrAt s k) 64 guard.1,ea]
  rfl

theorem regMem64_local (rex r am) : Local (regMem64 rex r am) := by
  apply Form.local_of_mem
  intro x m h g
  refine ⟨g,fun _ => ?_⟩
  let k := 3+am.tail.length
  have read := h.load (a := x.ea am k) (n := 64) g
  change Effect.mk (x.pc+BitVec.ofNat 64 k) x.regs
    ((cmpSpec (x.reg (Form.operandReg rex r)) (memLoad m (x.ea am k) 64)).store x.flags) .none = _
  rw [read]
  rfl

theorem ip205775 : Site 0x205775 (UserMap.sub64 0x48 0xca) :=
  ⟨UserMap.sub64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip205778 : Site 0x205778 (UserMap.sar64 0x48 0xfa 4) :=
  ⟨UserMap.sar64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip205786 : Site 0x205786 (UserMap.imul64 0x48 0xfa) :=
  ⟨UserMap.imul64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip205795 : Site 0x205795 (PrepCert.Form.move32X 0x41 0xf8) :=
  ⟨PrepCert.Form.move32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20579f : Site 0x20579f (regMem64 0x4a 2 (.abs (some 8) 3 0x20d0a0)) :=
  ⟨regMem64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,regMem64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2057b2 : Site 0x2057b2 (UserMap.sub64 0x48 0xc8) :=
  ⟨UserMap.sub64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2057b9 : Site 0x2057b9 (UserMap.imul32Imm32 0xf0 0xb823ee09) :=
  ⟨UserMap.imul32Imm32_ok _ _ rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.UserImage
