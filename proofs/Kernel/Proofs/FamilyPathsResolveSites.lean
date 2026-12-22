import Kernel.Proofs.DirectExtra
import Kernel.Proofs.MemCmpFamilyRules
import Kernel.Proofs.GprFamilyRegs
import Kernel.Proofs.ImmediateFamily
import Kernel.Proofs.ReadFamily
import Kernel.Proofs.NicExecForms
import Kernel.Proofs.ShiftFamilyRegs
import Kernel.Proofs.PrepParamsByteRegs
import Kernel.Proofs.SlotModel
import Kernel.Proofs.DwordCompareSlot
import Kernel.Proofs.UserAllocRunCompare
import Kernel.Proofs.EgressRunSlot
import Kernel.Proofs.HighCopyStackRxSites
import Kernel.Proofs.ScheduleRunPickSites
import Kernel.Proofs.FsRecoverySlotInodeForms
import Kernel.Proofs.ScheduleRunMode
import Kernel.Proofs.DwordCompareWriteSites
import Kernel.Proofs.FsRunResolveScanSites
import Kernel.Proofs.NetRunLegacy
import Kernel.Proofs.WordCompareOpenTailSites
import Kernel.Proofs.WordCompareOpenModeSites
import Kernel.Proofs.UserMapRunSlotVaSites

namespace Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

slot_rule Form.cmov32_ok
slot_rule Form.cmov32X_ok
slot_rule Form.cmp3D_ok
slot_rule Form.cmpMem32Imm8X_ok
slot_rule Form.cmpMem32RegX_ok
slot_rule Form.cmpRegMem32_ok
slot_rule Form.cmpRegMem8_ok
slot_rule Form.load32X_ok
slot_rule Form.move32X_ok
slot_rule Form.read8X_ok
slot_rule Form.setByteX_ok
slot_rule Form.shr32_ok
slot_rule Form.test32_ok
slot_rule Form.testF6_ok
slot_rule Form.xor32X_ok
slot_rule Form.test8_ok
slot_rule Form.test8X_ok

end Kernel.Proofs.Direct.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

theorem ip204038 : Site 0x204038 (Form.move32X 0x44 0xe8) :=
  ⟨Form.move32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl, Form.move32X_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20403b : Site 0x20403b (Direct.PrepMap.cmpImm32X 0x41 0xfd 0xff) :=
  ⟨PrepMap.cmpImm32X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip204042 : Site 0x204042 (Form.jcc 7 0x22) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204044 : Site 0x204044 (Form.move32X 0x44 0xe8) :=
  ⟨Form.move32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl, Form.move32X_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204047 : Site 0x204047 (Form.nop [0x66] (.sib 0 (some 0) 0 (.d32 0))) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.nop_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204050 : Site 0x204050 (Form.cmpMem8Imm8X 0x41 (.sib 12 (some 0) 0 .none) 0x2f) :=
  ⟨Form.cmpMem8Imm8X_ok _ _ _ (by unfold RexPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.cmpMem8Imm8X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204055 : Site 0x204055 (Form.jcc 5 0xf) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204057 : Site 0x204057 (Form.inc64 0x48 0xc0) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20405a : Site 0x20405a (Form.cmp3D 0x100) :=
  ⟨Form.cmp3D_ok _, Form.cmp3D_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20405f : Site 0x20405f (Form.jcc 5 0xef) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204066 : Site 0x204066 (PrepCert.Form.immByteX 0x41 0xb3 1) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.immByteX_raw _ _ _ (by unfold RexPrefix; decide) (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip204069 : Site 0x204069 (Form.cmp3D 0xff) :=
  ⟨Form.cmp3D_ok _, Form.cmp3D_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20406e : Site 0x20406e (Form.jcc 7 0xb) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204070 : Site 0x204070 (Form.move32 0xc0) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip204072 : Site 0x204072 (Form.cmpMem8Imm8X 0x41 (.sib 12 (some 0) 0 .none) 0) :=
  ⟨Form.cmpMem8Imm8X_ok _ _ _ (by unfold RexPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.cmpMem8Imm8X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204077 : Site 0x204077 (Form.setByteX 0x41 4 0xc3) :=
  ⟨Form.setByteX_ok _ _ _ (by unfold RexPrefix; decide) rfl, Form.setByteX_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20407b : Site 0x20407b (Form.move32X 0x44 0xc0) :=
  ⟨Form.move32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl, Form.move32X_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20407e : Site 0x20407e (Form.mulImm32 0x48 0xc8 0x2068) :=
  ⟨Form.mulImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip204085 : Site 0x204085 (Form.load32 2 (.base 1 (.d32 0x222af0))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20408b : Site 0x20408b (Form.move32 0xd6) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20408d : Site 0x20408d (Direct.PrepMemory.andImm32 0xe6 0xf000) :=
  ⟨PrepMemory.andImm32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip204093 : Site 0x204093 (Form.signed32 0x48 0xc0 0xffffffec) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20409a : Site 0x20409a (Form.imm32X 0x41 0xba 1) :=
  ⟨Form.imm32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2040a0 : Site 0x2040a0 (Direct.PrepMap.cmpImm32 0xfe 0x4000) :=
  ⟨PrepMap.cmpImm32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2040a6 : Site 0x2040a6 (Form.jcc32 5 0xfffffee1) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2040ac : Site 0x2040ac (Form.load32 0 (.base 1 (.d32 0x222af4))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2040b2 : Site 0x2040b2 (Form.move32 0xd6) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2040b4 : Site 0x2040b4 (Form.shr32 0xee 6) :=
  ⟨Form.shr32_ok _ _ rfl rfl, Form.shr32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2040b7 : Site 0x2040b7 (Form.load64 0x48 7 (.base 5 (.d8 0xb0))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2040bb : Site 0x2040bb (Form.cmpRegMem32 0 (.base 7 (.d32 0x2bc))) :=
  ⟨Form.cmpRegMem32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.cmpRegMem32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2040c1 : Site 0x2040c1 (Form.cmov32 5 0xf2) :=
  ⟨Form.cmov32_ok _ _ rfl, Form.cmov32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2040c4 : Site 0x2040c4 (Form.signed32 0x48 0xc0 0xfffffff3) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2040cb : Site 0x2040cb (Form.testF6 (.rex 0x40) 0xc6 1) :=
  ⟨Form.testF6_ok _ _ _ (by decide) (by decide) (by decide), Form.testF6_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2040cf : Site 0x2040cf (Form.jcc32 4 0xfffffeb8) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2040d5 : Site 0x2040d5 (Form.cmpMem8Imm8 (.base 3 .none) 0x2e) :=
  ⟨Form.cmpMem8Imm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.cmpMem8Imm8_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2040d8 : Site 0x2040d8 (Form.jcc 5 0x1b) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2040da : Site 0x2040da (Form.read8 0 (.base 3 (.d8 1))) :=
  ⟨Form.read8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.read8_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2040de : Site 0x2040de (Form.test32 0xc0) :=
  ⟨Form.test32_ok _ rfl, Form.test32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2040e0 : Site 0x2040e0 (Form.jcc32 4 0x11a) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2040e6 : Site 0x2040e6 (Form.cmp32 0xf8 0x2e) :=
  ⟨Form.cmp32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2040e9 : Site 0x2040e9 (Form.jcc 5 0xa) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2040eb : Site 0x2040eb (Form.cmpMem8Imm8 (.base 3 (.d8 2)) 0) :=
  ⟨Form.cmpMem8Imm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.cmpMem8Imm8_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2040ef : Site 0x2040ef (Form.jcc32 4 0x117) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2040f5 : Site 0x2040f5 (Form.signed32 0x49 0xc7 0xffffff01) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2040fc : Site 0x2040fc (Form.imm32X 0x41 0xbe 0x224b70) :=
  ⟨Form.imm32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip204102 : Site 0x204102 (Form.store64 0x48 0 (.base 5 (.d8 0xb8))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204106 : Site 0x204106 (Form.store32X 0x44 0 (.base 5 (.d8 0xd0))) :=
  ⟨Form.store32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20410a : Site 0x20410a (Form.store8X 0x44 3 (.base 5 (.d8 0xd7))) :=
  ⟨Form.store8X_ok _ _ _ (by unfold RexPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store8X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20410e : Site 0x20410e (Form.nop2) :=
  ⟨Form.nop2_ok, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip204110 : Site 0x204110 (PrepCert.Form.immByte 0xb2 1) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.immByte_raw 0xb2 1 (by decide) (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip204112 : Site 0x204112 (Form.cmpMem8 0x49 (.base 14 (.d8 0xd8)) 0) :=
  ⟨Form.cmpMem8_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.cmpMem8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204117 : Site 0x204117 (Form.jcc 4 0x57) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204119 : Site 0x204119 (Form.cmpMem32Imm8X 0x41 (.base 14 (.d8 0xf4)) 0) :=
  ⟨Form.cmpMem32Imm8X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.cmpMem32Imm8X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20411e : Site 0x20411e (Form.jcc 4 0x60) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204120 : Site 0x204120 (Form.cmpMem32RegX 0x45 0 (.base 14 (.d8 0xf0))) :=
  ⟨Form.cmpMem32RegX_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.cmpMem32RegX_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204124 : Site 0x204124 (Form.jcc 5 0x4a) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204126 : Site 0x204126 (Form.move 0x4c 0xf7) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204129 : Site 0x204129 (Form.move 0x48 0xde) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20412c : Site 0x20412c (Form.move 0x4c 0xcb) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20412f : Site 0x20412f (Form.call 0x2eec) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip204134 : Site 0x204134 (PrepCert.Form.immByte 0xb2 1) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.immByte_raw 0xb2 1 (by decide) (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip204136 : Site 0x204136 (Form.read8X 0x44 3 (.base 5 (.d8 0xd7))) :=
  ⟨Form.read8X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.read8X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20413b : Site 0x20413b (Form.imm32X 0x41 0xba 1) :=
  ⟨Form.imm32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip204141 : Site 0x204141 (Form.move 0x49 0xd9) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204144 : Site 0x204144 (Form.load32X 0x44 0 (.base 5 (.d8 0xd0))) :=
  ⟨Form.load32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204148 : Site 0x204148 (Form.load64 0x48 3 (.base 5 (.d8 0xa8))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20414c : Site 0x20414c (PrepCert.Form.immByte 0xb1 1) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.immByte_raw 0xb1 1 (by decide) (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20414e : Site 0x20414e (Form.test32 0xc0) :=
  ⟨Form.test32_ok _ rfl, Form.test32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip204150 : Site 0x204150 (Form.jcc 4 0x30) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204152 : Site 0x204152 (Form.lea 0x49 0 (.base 15 (.d32 0x100))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip204159 : Site 0x204159 (Form.store64 0x48 0 (.base 5 (.d8 0xb8))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20415d : Site 0x20415d (Form.xor32 0xc9) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20415f : Site 0x20415f (Form.test8 0xc9) :=
  ⟨Form.test8_ok _ rfl, Form.test8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip204161 : Site 0x204161 (Form.jcc 5 0x23) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204163 : Site 0x204163 (Form.jmp8 0x64) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip204170 : Site 0x204170 (PrepCert.Form.immByte 0xb1 1) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.immByte_raw 0xb1 1 (by decide) (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip204172 : Site 0x204172 (Form.test8 0xc9) :=
  ⟨Form.test8_ok _ rfl, Form.test8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip204174 : Site 0x204174 (Form.jcc 5 0x10) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204180 : Site 0x204180 (PrepCert.Form.immByte 0xb1 1) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.immByte_raw 0xb1 1 (by decide) (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip204182 : Site 0x204182 (Form.test8 0xc9) :=
  ⟨Form.test8_ok _ rfl, Form.test8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip204184 : Site 0x204184 (Form.jcc 4 0x43) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204186 : Site 0x204186 (Form.addImm32 0x49 0xc6 0x2068) :=
  ⟨Form.addImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20418d : Site 0x20418d (Form.inc64 0x49 0xc7) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip204190 : Site 0x204190 (Form.jcc32 5 0xffffff7a) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204196 : Site 0x204196 (Form.imm32 0xb9 0xffffffff) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20419b : Site 0x20419b (Form.load64 0x4c 6 (.base 5 (.d8 0xc0))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20419f : Site 0x20419f (Form.load64 0x4c 7 (.base 5 (.d8 0xc8))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2041a3 : Site 0x2041a3 (Form.test8X 0x45 0xdb) :=
  ⟨Form.test8X_ok _ _ (by unfold RexPrefix; decide) rfl, Form.test8X_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2041a6 : Site 0x2041a6 (Form.jcc 5 0x32) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2041a8 : Site 0x2041a8 (Form.xor32X 0x45 0xd2) :=
  ⟨Form.xor32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl, Form.xor32X_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2041ab : Site 0x2041ab (Form.cmp32 0xf9 0xff) :=
  ⟨Form.cmp32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2041ae : Site 0x2041ae (Form.cmov32X 0x44 5 0xc1) :=
  ⟨Form.cmov32X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl, Form.cmov32X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2041b2 : Site 0x2041b2 (Form.setByteX 0x41 4 0xc2) :=
  ⟨Form.setByteX_ok _ _ _ (by unfold RexPrefix; decide) rfl, Form.setByteX_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2041b6 : Site 0x2041b6 (Form.signed32 0x48 0xc0 0xfffffffe) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2041bd : Site 0x2041bd (Form.cmov64 0x4c 4 0xc8) :=
  ⟨Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2041c1 : Site 0x2041c1 (Form.move 0x4c 0xc8) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2041c4 : Site 0x2041c4 (Form.jmp32 0xfffffdc4) :=
  ⟨Form.jmp32_ok _, Form.jmp32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2041c9 : Site 0x2041c9 (Form.load64 0x4c 6 (.base 5 (.d8 0xc0))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2041cd : Site 0x2041cd (Form.load64 0x4c 7 (.base 5 (.d8 0xc8))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2041d1 : Site 0x2041d1 (Form.load64 0x48 1 (.base 5 (.d8 0xb8))) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2041d5 : Site 0x2041d5 (Form.test8X 0x45 0xdb) :=
  ⟨Form.test8X_ok _ _ (by unfold RexPrefix; decide) rfl, Form.test8X_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2041d8 : Site 0x2041d8 (Form.jcc 4 0xce) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2041da : Site 0x2041da (Form.move32X 0x44 0xc0) :=
  ⟨Form.move32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl, Form.move32X_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2041dd : Site 0x2041dd (Form.test8 0xd2) :=
  ⟨Form.test8_ok _ rfl, Form.test8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2041df : Site 0x2041df (Form.jcc 5 0x12) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2041e1 : Site 0x2041e1 (Form.legacyStoreImm8 (.base 3 .none) 0) :=
  ⟨Form.legacyStoreImm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.legacyStoreImm8_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2041e4 : Site 0x2041e4 (Form.move32 0xc8) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2041e6 : Site 0x2041e6 (Form.mulImm32 0x48 0xc0 0x2068) :=
  ⟨Form.mulImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2041ed : Site 0x2041ed (Form.load32 0 (.base 0 (.d32 0x222af8))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2041f3 : Site 0x2041f3 (Form.store32X 0x41 0 (.base 15 .none)) :=
  ⟨Form.store32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2041f6 : Site 0x2041f6 (Form.store32X 0x41 1 (.base 14 .none)) :=
  ⟨Form.store32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2041f9 : Site 0x2041f9 (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2041fb : Site 0x2041fb (Form.jmp32 0xfffffd8d) :=
  ⟨Form.jmp32_ok _, Form.jmp32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip204200 : Site 0x204200 (Form.xor32 0xd2) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip204202 : Site 0x204202 (Form.move32X 0x44 0xc1) :=
  ⟨Form.move32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl, Form.move32X_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204205 : Site 0x204205 (Form.test8X 0x45 0xdb) :=
  ⟨Form.test8X_ok _ _ (by unfold RexPrefix; decide) rfl, Form.test8X_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204208 : Site 0x204208 (Form.jcc 4 0x9e) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20420a : Site 0x20420a (Form.jmp8 0xce) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20420c : Site 0x20420c (Form.load32 1 (.base 1 (.d32 0x222af8))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204212 : Site 0x204212 (Form.xor32 0xd2) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip204214 : Site 0x204214 (Form.test8X 0x45 0xdb) :=
  ⟨Form.test8X_ok _ _ (by unfold RexPrefix; decide) rfl, Form.test8X_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204217 : Site 0x204217 (Form.jcc 5 0xc1) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204219 : Site 0x204219 (Form.jmp8 0x8d) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20421b : Site 0x20421b (Form.move32X 0x44 0xc0) :=
  ⟨Form.move32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl, Form.move32X_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20421e : Site 0x20421e (Form.mulImm32 0x48 0xc0 0x2068) :=
  ⟨Form.mulImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip204225 : Site 0x204225 (Form.load32 0 (.base 0 (.d32 0x222af8))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20422b : Site 0x20422b (Form.store32X 0x41 0 (.base 15 .none)) :=
  ⟨Form.store32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20422e : Site 0x20422e (Form.store32X 0x45 0 (.base 14 .none)) :=
  ⟨Form.store32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204231 : Site 0x204231 (Form.legacyStoreImm8 (.base 3 .none) 0) :=
  ⟨Form.legacyStoreImm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.legacyStoreImm8_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip204234 : Site 0x204234 (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip204236 : Site 0x204236 (Form.jmp8 7) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip207020 : Site 0x207020 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip207021 : Site 0x207021 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207024 : Site 0x207024 (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip207026 : Site 0x207026 (Form.xor32 0xc9) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip207028 : Site 0x207028 (Form.nop [] (.sib 0 (some 0) 0 (.d32 0))) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.nop_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207030 : Site 0x207030 (Form.read8 2 (.sib 7 (some 1) 0 .none)) :=
  ⟨Form.read8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.read8_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207034 : Site 0x207034 (Form.cmpRegMem8 2 (.sib 6 (some 1) 0 .none)) :=
  ⟨Form.cmpRegMem8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl (by decide), Form.cmpRegMem8_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207037 : Site 0x207037 (Form.jcc 5 0xd) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207039 : Site 0x207039 (Form.test8 0xd2) :=
  ⟨Form.test8_ok _ rfl, Form.test8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20703b : Site 0x20703b (Form.jcc 4 0xb) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20703d : Site 0x20703d (Form.inc64 0x48 0xc1) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207040 : Site 0x207040 (Form.compare8 0x48 0xf9 0x40) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.compare8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207044 : Site 0x207044 (Form.jcc 5 0xea) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207046 : Site 0x207046 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip207047 : Site 0x207047 (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

theorem ip207048 : Site 0x207048 (Form.imm32 0xb8 1) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20704d : Site 0x20704d (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20704e : Site 0x20704e (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
