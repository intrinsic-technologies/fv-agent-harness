import Kernel.Proofs.PrepMemoryRegs
import Kernel.Proofs.UserMapRunMasks
import Kernel.Proofs.PrepPciLatch
import Kernel.Proofs.PrepPciRegs
import Kernel.Proofs.PrepParamsByteRegs
import Kernel.Proofs.RegisterExtra
import Kernel.Proofs.FsRecoveryForms
import X86Proofs.Instructions.Or.Generated.R8Imm8.Step

namespace Kernel.Proofs.Direct.NicBar
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

irq_rule X86Proofs.or_r8_imm8_rex_step

def orByte (rex m : UInt8) (v : BitVec 8) : Form :=
  PrepParams.byteAlu (rex :: 0x80 :: m :: immBytes 8 v) (rmReg rex m) 1 fun x q =>
    orSpec (oracleBit q) ((x.reg (rmReg rex m)).setWidth 8) (v.signExtend 8)

theorem orByte_ok (rex m : UInt8) (v : BitVec 8) (hr : RexPrefix rex.toBitVec)
    (hm : modrmMod m = 3) (hu : modrmReg m = 1) : Verified (orByte rex m v) := by
  apply PrepParams.RegStep.direct
  apply PrepParams.aluRaw
  intro _ _ _ _ _ _ s _ h hc lo
  exact IRQ.Library.X86Proofs.or_r8_imm8_rex_step s h rex m v hr hm hu hc lo

theorem ip20913c : Site 0x20913c (Form.imm32 0xb8 0x1610000) :=
  ⟨Form.imm32_ok _ _ (by decide),Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209141 : Site 0x209141 (Form.imm32X 0x41 0xbf 0x1607000) :=
  ⟨Form.imm32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by decide),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip209147 : Site 0x209147 (Form.xor32 0xc9) :=
  ⟨Form.xor32_ok _ rfl,Form.xor32_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip209149 : Site 0x209149 (Form.read8 2 (.rip 0x42189a)) :=
  ⟨Form.read8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.read8_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209150 : Site 0x209150 (PrepPci.shl32 0xe2 4) :=
  ⟨PrepPci.shl32_ok _ _ rfl rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip20917a : Site 0x20917a (FsRecovery.Form16.read16 6 (.rip 0x421869)) :=
  ⟨FsRecovery.Form16.read16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    FsRecovery.Form16.read16_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209181 : Site 0x209181 (UserMap.test32Imm32 0xc6 0x100) :=
  ⟨UserMap.test32Imm32_ok _ _ rfl rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip209187 : Site 0x209187 (PrepCert.Form.setByteX 0x40 4 0xc7) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.setByteX_raw 0x40 4 0xc7 (by unfold RexPrefix; decide) rfl),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20918b : Site 0x20918b (orByte 0x40 0xcf 0x3c) :=
  ⟨orByte_ok _ _ _ (by unfold RexPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip209197 : Site 0x209197 (Form.inc32 0xc6) :=
  ⟨Form.inc32_ok _ rfl rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip2091a0 : Site 0x2091a0 (PrepMemory.addEax 0x800) :=
  ⟨PrepMemory.addEax_ok _,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip2091a5 : Site 0x2091a5 (Form.inc32 0xc1) :=
  ⟨Form.inc32_ok _ rfl rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip2091a7 : Site 0x2091a7 (PrepPci.cmpEax 0x1620000) :=
  ⟨PrepPci.cmpEax_ok _,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip2091ac : Site 0x2091ac (Form.jcc 5 0x9b) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2091ae : Site 0x2091ae (FsRecovery.Form16.read16 0 (.rip 0x421835)) :=
  ⟨FsRecovery.Form16.read16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    FsRecovery.Form16.read16_local _ _,by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.NicBar
