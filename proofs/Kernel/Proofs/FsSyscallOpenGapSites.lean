import Kernel.Proofs.FamilySites
import Kernel.Proofs.ImmediateFamilyExtra
import Kernel.Proofs.ShiftFamilyFixed
import Kernel.Proofs.WordCompareOpenSites
import Kernel.Proofs.SlotModelReuse
import Kernel.Proofs.FamilyPathsResolveSites
import Kernel.Proofs.FamilyVectorIOSlotSites
import Kernel.Proofs.FamilyWait4Slot
import Kernel.Proofs.FamilyPathsMkdirSites
import Kernel.Proofs.UserMapRunSlotVaSites
import Kernel.Proofs.PrepPciLatch
import Kernel.Proofs.PrepMemoryRegs
import Kernel.Proofs.DwordCompareSlot
import Kernel.Proofs.IngressRunLogic
import Kernel.Proofs.UserMapRunSlotRegs

namespace Kernel.Proofs.Direct.FsRun.OpenGap
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000

theorem ip203cbf : Site 0x203cbf (Form.signed32 0x48 0xc0 0xffffffea) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203cca : Site 0x203cca (Form.jcc32 4 0x22e) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203cf3 : Site 0x203cf3 (Form.move32 0xde) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203cf7 : Site 0x203cf7 (Form.signed32 0x48 0xc0 0xffffffef) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203d02 : Site 0x203d02 (Form.jcc32 4 0x1f6) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203d08 : Site 0x203d08 (Form.mulImm32 0x48 0xc9 0x2068) :=
  ⟨Form.mulImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203d1f : Site 0x203d1f (Form.jcc32 5 0xbc) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203d25 : Site 0x203d25 (Form.xor32 0xf6) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip203d27 : Site 0x203d27 (Form.signed32 0x48 0xc0 0xffffffeb) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203d34 : Site 0x203d34 (Form.jcc32 5 0xf6) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203d3a : Site 0x203d3a (Form.imm32 0xbf 4) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203d42 : Site 0x203d42 (Form.jcc32 4 0xbe) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203d48 : Site 0x203d48 (Form.jmp32 0xe3) :=
  ⟨Form.jmp32_ok _, Form.jmp32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip203d55 : Site 0x203d55 (Form.signed32 0x48 0xc0 0xfffffffe) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203d5f : Site 0x203d5f (Form.jcc32 4 0x199) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203d65 : Site 0x203d65 (Form.load32 7 (.base 5 (.d8 0xd0))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203d68 : Site 0x203d68 (Form.mulImm32 0x48 0xf7 0x2068) :=
  ⟨Form.mulImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203d76 : Site 0x203d76 (Form.jcc32 4 0x182) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203d83 : Site 0x203d83 (Form.load32 0 (.base 6 (.d32 0x222af0))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203d89 : Site 0x203d89 (Form.move32X 0x41 0xc0) :=
  ⟨Form.move32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl, Form.move32X_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203d90 : Site 0x203d90 (Form.cmpMem32Reg 1 (.base 6 (.d32 0x222af4))) :=
  ⟨Form.cmpMem32Reg_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.cmpMem32Reg_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203d9d : Site 0x203d9d (Form.signed32 0x48 0xc0 0xfffffff3) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203da4 : Site 0x203da4 (Form.testF6 (.rex 0x41) 0xc0 3) :=
  ⟨Form.testF6_ok _ _ _ (by decide) (by decide) (by decide), Form.testF6_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203da8 : Site 0x203da8 (Form.jcc32 5 0x150) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203dae : Site 0x203dae (Form.move 0x49 0xd4) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203db1 : Site 0x203db1 (Form.move 0x4c 0xfa) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203dc0 : Site 0x203dc0 (Form.imm32 0xbe 0x629400) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203dc5 : Site 0x203dc5 (Form.call 0xfffffd96) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip203dca : Site 0x203dca (Form.test64 0x48 0xc0) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203dcd : Site 0x203dcd (Form.jcc32 8 0x11c) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203dd3 : Site 0x203dd3 (Form.store32 0 (.base 5 (.d8 0xd4))) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203dd6 : Site 0x203dd6 (Form.imm32X 0x41 0xbd 1) :=
  ⟨Form.imm32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203ddc : Site 0x203ddc (Form.jmp32 0x111) :=
  ⟨Form.jmp32_ok _, Form.jmp32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip203de1 : Site 0x203de1 (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip203de3 : Site 0x203de3 (Form.imm83 .cmp (.rex 0x41) 0xfc 1) :=
  ⟨Form.imm83_ok _ _ _ _ (by decide) (by decide) (by decide), Form.imm83_local _ _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203de7 : Site 0x203de7 (Form.setByte 5 0xc0) :=
  ⟨Form.setByte_ok _ _ rfl (by decide), Form.setByte_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203dea : Site 0x203dea (Form.test32X 0x45 0xe4) :=
  ⟨Form.test32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl, Form.test32X_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203df4 : Site 0x203df4 (Form.imm32 0xbe 4) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203df9 : Site 0x203df9 (Form.cmov32 5 0xf0) :=
  ⟨Form.cmov32_ok _ _ rfl, Form.cmov32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203dfc : Site 0x203dfc (Form.move32 0xdf) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203dfe : Site 0x203dfe (Form.shr32 0xef 8) :=
  ⟨Form.shr32_ok _ _ rfl rfl, Form.shr32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203e01 : Site 0x203e01 (Form.imm83 .band .legacy 0xe7 2) :=
  ⟨Form.imm83_ok _ _ _ _ (by decide) (by decide) (by decide), Form.imm83_local _ _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203e06 : Site 0x203e06 (Form.load32 0 (.base 1 (.d32 0x222af4))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203e0c : Site 0x203e0c (Form.load32 1 (.base 1 (.d32 0x222af0))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203e12 : Site 0x203e12 (Form.move32 0xce) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203e14 : Site 0x203e14 (Form.shr32 0xee 6) :=
  ⟨Form.shr32_ok _ _ rfl rfl, Form.shr32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203e1e : Site 0x203e1e (Form.cmov32 5 0xf1) :=
  ⟨Form.cmov32_ok _ _ rfl, Form.cmov32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203e21 : Site 0x203e21 (Form.not32 0xd6) :=
  ⟨Form.not32_ok _ rfl rfl, Form.not32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip203e23 : Site 0x203e23 (Form.test32 0xf7) :=
  ⟨Form.test32_ok _ rfl, Form.test32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip203e25 : Site 0x203e25 (Form.setByteX 0x40 4 0xc6) :=
  ⟨Form.setByteX_ok _ _ _ (by unfold RexPrefix; decide) rfl, Form.setByteX_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203e29 : Site 0x203e29 (Form.signed32 0x48 0xc0 0xfffffff3) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203e30 : Site 0x203e30 (Form.xor32X 0x45 0xed) :=
  ⟨Form.xor32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl, Form.xor32X_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203e33 : Site 0x203e33 (Form.test8X 0x40 0xf6) :=
  ⟨Form.test8X_ok _ _ (by unfold RexPrefix; decide) rfl, Form.test8X_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203e36 : Site 0x203e36 (Form.jcc32 4 0xc2) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.FsRun.OpenGap

namespace Kernel.Proofs.Direct.SlotModel
set_option maxRecDepth 8192
set_option maxHeartbeats 380000
slot_rule Form.shr32X_ok
slot_rule PrepPci.orImm32_ok
slot_rule Form.not32X_ok
slot_rule FamilySample.ip203d96
slot_rule Form.lea32_ok
slot_rule FsRun.OpenGap.ip203cbf
slot_rule FsRun.OpenGap.ip203cca
slot_rule FsRun.OpenGap.ip203cf3
slot_rule FsRun.OpenGap.ip203cf7
slot_rule FsRun.OpenGap.ip203d02
slot_rule FsRun.OpenGap.ip203d08
slot_rule FsRun.OpenGap.ip203d1f
slot_rule FsRun.OpenGap.ip203d25
slot_rule FsRun.OpenGap.ip203d27
slot_rule FsRun.OpenGap.ip203d34
slot_rule FsRun.OpenGap.ip203d3a
slot_rule FsRun.OpenGap.ip203d42
slot_rule FsRun.OpenGap.ip203d48
slot_rule FsRun.OpenGap.ip203d55
slot_rule FsRun.OpenGap.ip203d5f
slot_rule FsRun.OpenGap.ip203d65
slot_rule FsRun.OpenGap.ip203d68
slot_rule FsRun.OpenGap.ip203d76
slot_rule FsRun.OpenGap.ip203d83
slot_rule FsRun.OpenGap.ip203d89
slot_rule FsRun.OpenGap.ip203d90
slot_rule FsRun.OpenGap.ip203d9d
slot_rule FsRun.OpenGap.ip203da4
slot_rule FsRun.OpenGap.ip203da8
slot_rule FsRun.OpenGap.ip203dae
slot_rule FsRun.OpenGap.ip203db1
slot_rule FsRun.OpenGap.ip203dc0
slot_rule FsRun.OpenGap.ip203dc5
slot_rule FsRun.OpenGap.ip203dca
slot_rule FsRun.OpenGap.ip203dcd
slot_rule FsRun.OpenGap.ip203dd3
slot_rule FsRun.OpenGap.ip203dd6
slot_rule FsRun.OpenGap.ip203ddc
slot_rule FsRun.OpenGap.ip203de1
slot_rule FsRun.OpenGap.ip203de3
slot_rule FsRun.OpenGap.ip203de7
slot_rule FsRun.OpenGap.ip203dea
slot_rule FsRun.OpenGap.ip203df4
slot_rule FsRun.OpenGap.ip203df9
slot_rule FsRun.OpenGap.ip203dfc
slot_rule FsRun.OpenGap.ip203dfe
slot_rule FsRun.OpenGap.ip203e01
slot_rule FsRun.OpenGap.ip203e06
slot_rule FsRun.OpenGap.ip203e0c
slot_rule FsRun.OpenGap.ip203e12
slot_rule FsRun.OpenGap.ip203e14
slot_rule FsRun.OpenGap.ip203e1e
slot_rule FsRun.OpenGap.ip203e21
slot_rule FsRun.OpenGap.ip203e23
slot_rule FsRun.OpenGap.ip203e25
slot_rule FsRun.OpenGap.ip203e29
slot_rule FsRun.OpenGap.ip203e30
slot_rule FsRun.OpenGap.ip203e33
slot_rule FsRun.OpenGap.ip203e36
end Kernel.Proofs.Direct.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.FsRun.OpenGap
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000

theorem ip203cb8 : Site 0x203cb8 (Form.move32X 0x41 0xdc) :=
  ⟨Form.move32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl, Form.move32X_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203cbb : Site 0x203cbb (Form.imm83 .band (.rex 0x41) 0xe4 3) :=
  ⟨Form.imm83_ok _ _ _ _ (by decide) (by decide) (by decide), Form.imm83_local _ _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203cc6 : Site 0x203cc6 (Form.imm83 .cmp (.rex 0x41) 0xfc 3) :=
  ⟨Form.imm83_ok _ _ _ _ (by decide) (by decide) (by decide), Form.imm83_local _ _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203cf5 : Site 0x203cf5 (Form.not32 0xd6) :=
  ⟨Form.not32_ok _ rfl rfl, Form.not32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip203cfe : Site 0x203cfe (Form.testF6 (.rex 0x40) 0xc6 0xc0) :=
  ⟨Form.testF6_ok _ _ _ (by decide) (by decide) (by decide), Form.testF6_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203d3f : Site 0x203d3f (Form.test32X 0x45 0xe4) :=
  ⟨Form.test32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl, Form.test32X_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203d5c : Site 0x203d5c (Form.testF6 .legacy 0xc3 0x40) :=
  ⟨Form.testF6_ok _ _ _ (by decide) (by decide) (by decide), Form.testF6_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203d6f : Site 0x203d6f (Form.cmpMem32Imm8 (.base 6 (.d32 0x222afc)) 0) :=
  ⟨Form.cmpMem32Imm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.cmpMem32Imm8_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203d7c : Site 0x203d7c (Form.load32X 0x41 1 (.base 14 (.d32 0x2bc))) :=
  ⟨Form.load32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203d8c : Site 0x203d8c (Form.shr32X 0x41 0xe8 6) :=
  ⟨Form.shr32X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl, Form.shr32X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203db4 : Site 0x203db4 (PrepMemory.andImm32 0xe2 0x1ff) :=
  ⟨PrepMemory.andImm32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203dba : Site 0x203dba (PrepPci.orImm32 0xca 0x8000) :=
  ⟨PrepPci.orImm32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203ded : Site 0x203ded (Form.lea32 0 (.abs (some 0) 2 2)) :=
  ⟨Form.lea32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.lea32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203d2e : Site 0x203d2e (UserMap.test32Imm32 0xc3 0x200) :=
  ⟨UserMap.test32Imm32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203d9a : Site 0x203d9a (Form.not32X 0x41 0xd0) :=
  ⟨Form.not32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl rfl, Form.not32X_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203e04 : Site 0x203e04 (PrepPci.or32 0xf7) :=
  ⟨PrepPci.or32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.OpenGap
