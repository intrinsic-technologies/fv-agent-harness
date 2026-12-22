import Kernel.Proofs.DirectExtra
import Kernel.Proofs.PrepParamsByteRegs
import Kernel.Proofs.FsRecoveryForkWrites
import Kernel.Proofs.ProcRecoveryCountForms
import Kernel.Proofs.ProcRecoveryRegs
import Kernel.Proofs.RandomRunLoad
import Kernel.Proofs.PrepMapExtra

namespace Kernel.Proofs.Direct.ProcRecovery.Scan
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip206040 : Site 0x206040 (Form.store64 0x48 0 (.base 5 (.d8 0xb8))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206048 : Site 0x206048 (PrepCert.Form.setByteX 0x40 5 0xc7) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.setByteX_raw 0x40 5 0xc7 (by unfold RexPrefix; decide) rfl),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20604c : Site 0x20604c (Form.jcc32 4 0x129) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206052 : Site 0x206052 (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206054 : Site 0x206054 (Form.store64 0x48 0 (.base 5 (.d8 0xc8))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206058 : Site 0x206058 (Form.store64 0x4c 6 (.base 5 (.d8 0x98))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206060 : Site 0x206060 (Form.move 0x49 0xf0) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206066 : Site 0x206066 (Form.imm32X 0x41 0xbc 0x6295c0) :=
  ⟨Form.imm32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20606c : Site 0x20606c (Form.imm32X 0x41 0xbe 1) :=
  ⟨Form.imm32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206072 : Site 0x206072 (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206074 : Site 0x206074 (Form.store64 0x48 0 (.base 5 (.d8 0xc0))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206078 : Site 0x206078 (FsRecovery.Fork.storeImm32 (.base 5 (.d8 0xd0)) 0) :=
  ⟨FsRecovery.Fork.storeImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    FsRecovery.Fork.storeImm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20607f : Site 0x20607f (Form.move 0x4c 0xe8) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206082 : Site 0x206082 (Form.store64 0x4c 7 (.base 5 (.d8 0x90))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206086 : Site 0x206086 (Form.store64 0x48 6 (.base 5 (.d8 0xa8))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20608a : Site 0x20608a (Form.store64 0x4c 0 (.base 5 (.d8 0xb0))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20608e : Site 0x20608e (RandomRun.load32X 0x41 2 (.sib 12 none 0 .none)) :=
  ⟨RandomRun.load32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    RandomRun.load32X_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip206092 : Site 0x206092 (Form.move32 0xd1) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip206094 : Site 0x206094 (PrepMap.and32Imm8 0xe1 0xfe) :=
  ⟨PrepMap.and32Imm8_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip206097 : Site 0x206097 (Form.cmp32 0xf9 2) :=
  ⟨Form.cmp32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20609a : Site 0x20609a (Form.jcc 5 0xa) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20609c : Site 0x20609c (Form.imm32 0xb9 1) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2060a1 : Site 0x2060a1 (Form.jmp32 0x86) :=
  ⟨Form.jmp32_ok _, Form.jmp32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2060a6 : Site 0x2060a6 (Form.imm32 0xb9 4) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2060ab : Site 0x2060ab (Form.cmp32 0xfa 1) :=
  ⟨Form.cmp32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2060ae : Site 0x2060ae (Form.jcc 5 0x7c) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.ProcRecovery.Scan
