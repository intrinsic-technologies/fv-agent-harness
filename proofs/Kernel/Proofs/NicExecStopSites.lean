import Kernel.Proofs.PrepMapRegs
import Kernel.Proofs.NicExecForms

namespace Kernel.Proofs.Direct.NicExec
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem ip209420 : Site 0x209420 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide),Form.push_local _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip209421 : Site 0x209421 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,Form.move_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip209424 : Site 0x209424 (Form.push 0x53) :=
  ⟨Form.push_ok _ (by decide),Form.push_local _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip209425 : Site 0x209425 (Form.push 0x50) :=
  ⟨Form.push_ok _ (by decide),Form.push_local _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip209426 : Site 0x209426 (Form.legacyStoreImm32 (.rip 0x4215a8) 0) :=
  ⟨Form.legacyStoreImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,Form.legacyStoreImm32_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip209430 : Site 0x209430 (PrepMap.test32 0xff) :=
  ⟨PrepMap.test32_ok _ rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip209432 : Site 0x209432 (Form.jcc 4 0x15) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip209449 : Site 0x209449 (Form.imm32 0xbb 0xa8000054) :=
  ⟨Form.imm32_ok _ _ (by decide),Form.imm32_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip209462 : Site 0x209462 (Form.imm32 0xbf 8) :=
  ⟨Form.imm32_ok _ _ (by decide),Form.imm32_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip209467 : Site 0x209467 (Form.imm32 0xbe 8) :=
  ⟨Form.imm32_ok _ _ (by decide),Form.imm32_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip20946c : Site 0x20946c (Form.call 0x7bf) :=
  ⟨Form.call_ok _,Form.call_local _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip209471 : Site 0x209471 (PrepMap.test32 0xc0) :=
  ⟨PrepMap.test32_ok _ rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip209473 : Site 0x209473 (Form.jcc 5 6) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip20947b : Site 0x20947b (Form.add8 0x48 0xc4 8) :=
  ⟨Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,Form.add8_local _ _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip20947f : Site 0x20947f (Form.pop 0x5b) :=
  ⟨Form.pop_ok _ (by decide),Form.pop_local _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip209480 : Site 0x209480 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide),Form.pop_local _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip209481 : Site 0x209481 Form.ret :=
  ⟨Form.ret_ok,Form.ret_local,
    by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.NicExec
