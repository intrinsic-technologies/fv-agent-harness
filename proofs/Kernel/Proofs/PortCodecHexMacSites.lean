import Kernel.Proofs.DirectBytes
import Kernel.Proofs.UserMapRunRegs

namespace Kernel.Proofs.Direct.Console.Hex
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure MacEnd (pc entry exit : Addr) (d : BitVec 8) : Prop where
  inc : Site pc (Form.inc64 0x48 0xc2)
  cmp : Site (pc+3) (Form.compare8 0x48 0xfa 6)
  jne : Site (pc+3+4) (Form.jcc 5 d)
  loop : pc+3+4+2+d.signExtend 64 = entry
  done : pc+3+4+2 = exit
  low : entry.toNat < 2^30

private theorem MacEnd.check {pc entry exit : Addr} {d : BitVec 8}
    (code : Encoded pc (Form.inc64 0x48 0xc2).bytes ∧
      Encoded (pc+3) (Form.compare8 0x48 0xfa 6).bytes ∧
      Encoded (pc+3+4) (Form.jcc 5 d).bytes ∧
      pc+3+4+2+d.signExtend 64 = entry ∧ pc+3+4+2 = exit ∧ entry.toNat < 2^30) :
    MacEnd pc entry exit d := by
  obtain ⟨a,b,c,rest⟩ := code
  exact ⟨⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl,
      Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),a,by intro s t; rfl⟩,
    ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,Form.compare8_local _ _ _,
      b,by intro s t; rfl⟩,
    ⟨Form.jcc_ok _ _,Form.jcc_local _ _,c,by intro s t; rfl⟩,rest.1,rest.2.1,rest.2.2⟩

structure FirstStart : Prop where
  online : Site 0x20a1c0 (Form.read8 6 (.sib 0 (some 2) 0 .none))
  offline : Site 0x20a1c0 (Form.rom8 6 (.sib 0 (some 2) 0 .none))
  count : Site 0x20a1c4 (Form.imm32 0xb9 4)
  nop : Site 0x20a1c9 (Form.nop [] (.base 0 (.d32 0)))

theorem ip20a1c0 : FirstStart := by
  have code : Encoded 0x20a1c0 (Form.read8 6 (.sib 0 (some 2) 0 .none)).bytes ∧
      Encoded 0x20a1c4 (Form.imm32 0xb9 4).bytes ∧
      Encoded 0x20a1c9 (Form.nop [] (.base 0 (.d32 0))).bytes := by decide +kernel
  exact ⟨⟨Form.read8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
      Form.read8_local _ _,code.1,by intro s t; rfl⟩,
    ⟨Form.rom8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
      Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),code.1,by intro s t; rfl⟩,
    ⟨Form.imm32_ok _ _ (by decide),Form.imm32_local _ _,code.2.1,by intro s t; rfl⟩,
    ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide)
      rfl rfl,Form.nop_local _ _,code.2.2,by intro s t; rfl⟩⟩

theorem ip20a1fc : MacEnd 0x20a1fc 0x20a1c0 0x20a205 0xbb :=
  .check (by decide +kernel)

structure SecondStart : Prop where
  load : Site 0x20a270 (Form.read8 6 (.base 2 (.d32 0x20c3c0)))
  move : Site 0x20a277 (Form.move 0x49 0xc7)
  sub : Site 0x20a27a (UserMap.sub64 0x4d 0xf7)
  count : Site 0x20a27d (Form.imm32 0xb9 4)
  nop : Site 0x20a282 (Form.nop [0x66,0x66,0x66,0x66,0x66,0x2e] (.sib 0 (some 0) 0 (.d32 0)))

theorem ip20a270 : SecondStart := by
  have code : Encoded 0x20a270 (Form.read8 6 (.base 2 (.d32 0x20c3c0))).bytes ∧
      Encoded 0x20a277 (Form.move 0x49 0xc7).bytes ∧
      Encoded 0x20a27a (UserMap.sub64 0x4d 0xf7).bytes ∧
      Encoded 0x20a27d (Form.imm32 0xb9 4).bytes ∧
      Encoded 0x20a282
        (Form.nop [0x66,0x66,0x66,0x66,0x66,0x2e] (.sib 0 (some 0) 0 (.d32 0))).bytes :=
    by decide +kernel
  obtain ⟨a,b,c,d,e⟩ := code
  exact ⟨⟨Form.read8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
      Form.read8_local _ _,a,by intro s t; rfl⟩,
    ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,Form.move_local _ _,b,by intro s t; rfl⟩,
    ⟨UserMap.sub64_ok _ _ (by unfold RexWPrefix; decide) rfl,
      Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),c,by intro s t; rfl⟩,
    ⟨Form.imm32_ok _ _ (by decide),Form.imm32_local _ _,d,by intro s t; rfl⟩,
    ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide)
      rfl rfl,Form.nop_local _ _,e,by intro s t; rfl⟩⟩

theorem ip20a2bc : MacEnd 0x20a2bc 0x20a270 0x20a2c5 0xab :=
  .check (by decide +kernel)

end Kernel.Proofs.Direct.Console.Hex
