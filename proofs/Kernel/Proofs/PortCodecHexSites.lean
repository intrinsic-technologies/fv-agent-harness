import Kernel.Proofs.PortCodecHexForms
import Kernel.Proofs.PrepMapExtra
import Kernel.Proofs.RandomRunRotate

namespace Kernel.Proofs.Direct.Console.Hex
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure MacSites (pc : Addr) : Prop where
  mov : Site pc (Form.move32 0xf7)
  shr : Site (pc+2) (RandomRun.shrCL32 0xef)
  mask : Site (pc+2+2) (PrepMap.and32Imm8 0xe7 15)
  letter : Site (pc+7) (PrepMap.lea32X 0x44 0 (.base 7 (.d8 87)))
  number : Site (pc+7+4) (PrepMap.lea32X 0x44 1 (.base 7 (.d8 48)))
  cmp : Site (pc+7+4+4) (Form.cmp32 0xff 10)
  decimal : Site (pc+7+4+4+3) (extendByteX 0x41 0xf9)
  alpha : Site (pc+7+4+4+3+4) (extendByteX 0x45 0xc0)
  choose : Site (pc+7+4+4+3+4+4) (PrepMap.cmov32X 0x44 2 0xc7)
  store : Site (pc+30) (Form.store8X 0x45 0 (.base 14 .none))

structure WordSites (pc : Addr) (disp : BitVec 8) : Prop where
  mov : Site pc (Form.move32 0xc2)
  shr : Site (pc+2) (RandomRun.shrCL32 0xea)
  mask : Site (pc+2+2) (PrepMap.and32Imm8 0xe2 15)
  letter : Site (pc+7) (PrepMap.lea32 6 (.base 2 (.d8 87)))
  number : Site (pc+7+3) (PrepMap.lea32 7 (.base 2 (.d8 48)))
  cmp : Site (pc+7+3+3) (Form.cmp32 0xfa 10)
  decimal : Site (pc+7+3+3+3) (extendByteX 0x40 0xd7)
  alpha : Site (pc+7+3+3+3+4) (extendByteX 0x40 0xf6)
  choose : Site (pc+7+3+3+3+4+4) (PrepMap.cmov32 2 0xf2)
  store : Site (pc+27) (Form.store8X 0x41 6 (.base 14 (.d8 disp)))

macro "hex_reg " proof:term:max : term =>
  `(⟨$proof,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩)

private theorem MacSites.check (pc : Addr)
    (code : Encoded pc (Form.move32 0xf7).bytes ∧
      Encoded (pc+2) (RandomRun.shrCL32 0xef).bytes ∧
      Encoded (pc+2+2) (PrepMap.and32Imm8 0xe7 15).bytes ∧
      Encoded (pc+7) (PrepMap.lea32X 0x44 0 (.base 7 (.d8 87))).bytes ∧
      Encoded (pc+7+4) (PrepMap.lea32X 0x44 1 (.base 7 (.d8 48))).bytes ∧
      Encoded (pc+7+4+4) (Form.cmp32 0xff 10).bytes ∧
      Encoded (pc+7+4+4+3) (extendByteX 0x41 0xf9).bytes ∧
      Encoded (pc+7+4+4+3+4) (extendByteX 0x45 0xc0).bytes ∧
      Encoded (pc+7+4+4+3+4+4) (PrepMap.cmov32X 0x44 2 0xc7).bytes ∧
      Encoded (pc+30) (Form.store8X 0x45 0 (.base 14 .none)).bytes) : MacSites pc := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j⟩ := code
  exact ⟨
    ⟨Form.move32_ok _ rfl,
      Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),a,by intro s t; rfl⟩,
    ⟨RandomRun.shrCL32_ok _ rfl rfl,
      Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),b,by intro s t; rfl⟩,
    ⟨PrepMap.and32Imm8_ok _ _ rfl rfl,
      Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),c,by intro s t; rfl⟩,
    ⟨PrepMap.lea32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
      Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),d,by intro s t; rfl⟩,
    ⟨PrepMap.lea32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
      Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),e,by intro s t; rfl⟩,
    ⟨Form.cmp32_ok _ _ rfl rfl,
      Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),f,by intro s t; rfl⟩,
    ⟨extendByteX_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
      Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),g,by intro s t; rfl⟩,
    ⟨extendByteX_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
      Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),h,by intro s t; rfl⟩,
    ⟨PrepMap.cmov32X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl,
      Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),i,by intro s t; rfl⟩,
    ⟨Form.store8X_ok _ _ _ (by unfold RexPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
      Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),j,by intro s t; rfl⟩⟩

private theorem WordSites.check (pc : Addr) (disp : BitVec 8)
    (code : Encoded pc (Form.move32 0xc2).bytes ∧
      Encoded (pc+2) (RandomRun.shrCL32 0xea).bytes ∧
      Encoded (pc+2+2) (PrepMap.and32Imm8 0xe2 15).bytes ∧
      Encoded (pc+7) (PrepMap.lea32 6 (.base 2 (.d8 87))).bytes ∧
      Encoded (pc+7+3) (PrepMap.lea32 7 (.base 2 (.d8 48))).bytes ∧
      Encoded (pc+7+3+3) (Form.cmp32 0xfa 10).bytes ∧
      Encoded (pc+7+3+3+3) (extendByteX 0x40 0xd7).bytes ∧
      Encoded (pc+7+3+3+3+4) (extendByteX 0x40 0xf6).bytes ∧
      Encoded (pc+7+3+3+3+4+4) (PrepMap.cmov32 2 0xf2).bytes ∧
      Encoded (pc+27) (Form.store8X 0x41 6 (.base 14 (.d8 disp))).bytes) : WordSites pc disp := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j⟩ := code
  exact ⟨
    ⟨Form.move32_ok _ rfl,
      Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),a,by intro s t; rfl⟩,
    ⟨RandomRun.shrCL32_ok _ rfl rfl,
      Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),b,by intro s t; rfl⟩,
    ⟨PrepMap.and32Imm8_ok _ _ rfl rfl,
      Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),c,by intro s t; rfl⟩,
    ⟨PrepMap.lea32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
      Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),d,by intro s t; rfl⟩,
    ⟨PrepMap.lea32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
      Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),e,by intro s t; rfl⟩,
    ⟨Form.cmp32_ok _ _ rfl rfl,
      Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),f,by intro s t; rfl⟩,
    ⟨extendByteX_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
      Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),g,by intro s t; rfl⟩,
    ⟨extendByteX_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
      Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),h,by intro s t; rfl⟩,
    ⟨PrepMap.cmov32_ok _ _ rfl,
      Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),i,by intro s t; rfl⟩,
    ⟨Form.store8X_ok _ _ _ (by unfold RexPrefix; decide) (by exact ⟨by decide,by intro h; cases h⟩) rfl rfl,
      Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),j,by intro s t; rfl⟩⟩

theorem ip20a1d0 : MacSites 0x20a1d0 := .check _ (by decide +kernel)
theorem ip20a290 : MacSites 0x20a290 := .check _ (by decide +kernel)
theorem ip20a220 : WordSites 0x20a220 0xfc := .check _ _ (by decide +kernel)
theorem ip20a2e0 : WordSites 0x20a2e0 0xec := .check _ _ (by decide +kernel)
theorem ip20a320 : WordSites 0x20a320 0xed := .check _ _ (by decide +kernel)
theorem ip20a370 : WordSites 0x20a370 1 := .check _ _ (by decide +kernel)

end Kernel.Proofs.Direct.Console.Hex
