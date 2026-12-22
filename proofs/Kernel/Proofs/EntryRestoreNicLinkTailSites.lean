import Kernel.Proofs.PrepMapExtra
import Kernel.Proofs.BranchJump
import Kernel.Proofs.PrepParamsByteRegs

namespace Kernel.Proofs.Direct.EntryRestore.Nic
open X86Proofs

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

theorem ip209212 : Site 0x209212 (PrepCert.Form.testBytesX 0x40 0xf6) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.testBytesX_raw 0x40 0xf6 (by unfold RexPrefix; decide) rfl),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip209215 : Site 0x209215 (Form.jcc 4 0x58) :=
  ⟨Form.jcc_ok _ _,
    Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209227 : Site 0x209227 (Form.xor32 0xf6) :=
  ⟨Form.xor32_ok _ rfl,
    Form.xor32_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip209229 : Site 0x209229 (Form.imm32 0xba 1) :=
  ⟨Form.imm32_ok _ _ (by decide),
    Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20922e : Site 0x20922e (PrepCert.Form.cmpByteX 0x41 0xf8 1) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.cmpByteX_raw 0x41 0xf8 1 (by unfold RexPrefix; decide) rfl rfl),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip209232 : Site 0x209232 (Form.jcc 7 0xde) :=
  ⟨Form.jcc_ok _ _,
    Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20925b : Site 0x20925b (PrepMap.and32Imm8 0xe2 1) :=
  ⟨PrepMap.and32Imm8_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20925e : Site 0x20925e (Form.store32 2 (.base 5 (.d8 0xd4))) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.store32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209261 : Site 0x209261 (Form.inc32 0xc3) :=
  ⟨Form.inc32_ok _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip209263 : Site 0x209263 (Form.xor32 0xd2) :=
  ⟨Form.xor32_ok _ rfl,
    Form.xor32_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip209268 : Site 0x209268 (Form.jmp8 0xa8) :=
  ⟨Form.jmp8_ok _,
    Form.jmp8_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip20935a : Site 0x20935a (PrepCert.Form.testBytesX 0x40 0xf6) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.testBytesX_raw 0x40 0xf6 (by unfold RexPrefix; decide) rfl),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20935d : Site 0x20935d (Form.jcc 4 0x67) :=
  ⟨Form.jcc_ok _ _,
    Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20936f : Site 0x20936f (Form.xor32 0xf6) :=
  ⟨Form.xor32_ok _ rfl,
    Form.xor32_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip209371 : Site 0x209371 (Form.imm32 0xba 1) :=
  ⟨Form.imm32_ok _ _ (by decide),
    Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip209376 : Site 0x209376 (PrepCert.Form.cmpByteX 0x41 0xf8 1) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.cmpByteX_raw 0x41 0xf8 1 (by unfold RexPrefix; decide) rfl rfl),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20937a : Site 0x20937a (Form.jcc 7 0xde) :=
  ⟨Form.jcc_ok _ _,
    Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2093a3 : Site 0x2093a3 (PrepMap.and32Imm8 0xe2 1) :=
  ⟨PrepMap.and32Imm8_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2093a6 : Site 0x2093a6 (Form.store32 2 (.base 5 (.d8 0xd4))) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.store32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2093a9 : Site 0x2093a9 (Form.inc32 0xc0) :=
  ⟨Form.inc32_ok _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2093ab : Site 0x2093ab (Form.xor32 0xd2) :=
  ⟨Form.xor32_ok _ rfl,
    Form.xor32_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip2093b0 : Site 0x2093b0 (Form.jmp8 0xa8) :=
  ⟨Form.jmp8_ok _,
    Form.jmp8_local _,by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.EntryRestore.Nic
