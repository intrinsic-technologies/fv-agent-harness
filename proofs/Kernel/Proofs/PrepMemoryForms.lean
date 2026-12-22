import Kernel.Proofs.PrepMemoryLegacy
import Kernel.Proofs.PrepMemoryRegs
import Kernel.Proofs.PrepCertMemory

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000

namespace PrepCert.Form
def storeImm32Legacy (am : AddrMode) (v : BitVec 32) : Form where
  bytes := PrepMemory.Legacy.bytes am v
  book := record (6+am.tail.length) .store (fun _ => false)
  guard x := Store x.ram (x.ea am (6+am.tail.length)) 4
  eval x _ :=
    let k := 6+am.tail.length
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,x.flags,.store (x.ea am k) (v.signExtend 32)⟩

theorem storeImm32Legacy_ok (am : AddrMode) (v : BitVec 32)
    (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) :
    Verified (storeImm32Legacy am v) := by
  intro _ _ _ _ _ s h _ hc g
  let k := 6+am.tail.length
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Store s.external (am.addrAt s k) 4 := ea.symm ▸
    (show Store s.external ((project s).ea am k) 4 from g)
  have step := PrepMemory.Legacy.store s h.armed am v hv hx hb (h.encodedAt hc) (h.low hc)
    (h.writable guard)
  refine ⟨⟨g.2,g.1.2.2.2⟩,_,step,rfl,rfl,advancePC h.armed.ready _,rfl,rfl,?_,.memory "store"⟩
  rw [afterStep_store_external]
  apply Eq.trans (ram_write _ _ _)
  change (Write.store (am.addrAt s k) (v.signExtend 32)).ram s.external = _
  rw [ea]; rfl

theorem storeImm32Legacy_local (am v) : Local (storeImm32Legacy am v) :=
  local_of_mem (fun _ _ fr g => ⟨Store.frame g fr,fun _ => rfl⟩)

end PrepCert.Form

namespace PrepMemory
theorem Legacy.Checked.site {pc : Addr} {am : AddrMode} {v : BitVec 32}
    (hc : Legacy.Checked pc am v) : PrepCert.Site pc (PrepCert.Form.storeImm32Legacy am v) :=
  ⟨PrepCert.Form.storeImm32Legacy_ok _ _ hc.valid hc.x hc.b,
    PrepCert.Form.storeImm32Legacy_local _ _,hc.code,hc.running,
    ⟨6+am.tail.length,.store,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem addEax_prep (v : BitVec 32) : PrepCert.Verified (addEax v) := by
  apply PrepCert.Form.alu_ok (.inr rfl)
  intro _ _ s h hc lo
  exact IRQ.Library.X86Proofs.add_eax_imm32_step s h v hc lo

theorem neg32_prep (m : UInt8) (hm : modrmMod m = 3) (hu : modrmReg m = 3) :
    PrepCert.Verified (neg32 m) := by
  apply PrepCert.Form.alu_ok (.inr rfl)
  intro _ _ s h hc lo
  exact IRQ.Library.X86Proofs.neg_r32_step s h m hm hu hc lo

theorem andImm32_prep (m : UInt8) (v : BitVec 32)
    (hm : modrmMod m = 3) (hu : modrmReg m = 4) : PrepCert.Verified (andImm32 m v) := by
  apply PrepCert.Form.alu_ok (.inr rfl)
  intro _ _ s h hc lo
  exact IRQ.Library.X86Proofs.and_r32_imm32_step s h m v hm hu hc lo

theorem ip20aba1 : PrepCert.Site 0x20aba1 (addEax 0xb00000) :=
  ⟨addEax_prep _,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   tools_end_code,by decide,⟨5,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ac0c : PrepCert.Site 0x20ac0c (neg32 0xda) :=
  ⟨neg32_prep _ rfl rfl,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   pad_neg_code,by decide,⟨2,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ac0e : PrepCert.Site 0x20ac0e (andImm32 0xe2 0xfff) :=
  ⟨andImm32_prep _ _ rfl rfl,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   pad_mask_code,by decide,⟨6,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

end PrepMemory
end Kernel.Proofs.Direct
