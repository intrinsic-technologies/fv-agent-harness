import Kernel.Proofs.EntryRestoreNicRules
import Kernel.Proofs.ProcRecoveryRegs
import Kernel.Proofs.PrepMapRegs
import Kernel.Proofs.PrepPciLatch

namespace Kernel.Proofs.Direct.EntryRestore.Nic
open X86Proofs

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

theorem ip208ce1 : Site 0x208ce1 (ProcRecovery.movzx16X 0x41 0xcf) :=
  ⟨ProcRecovery.movzx16X_ok _ _ (by unfold RexNoWPrefix; decide) rfl, ProcRecovery.movzx16X_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip208d18 : Site 0x208d18 (cmp16X 0x44 0xf8) :=
  ⟨cmp16X_ok _ _ (by unfold RexNoWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip208d4a : Site 0x208d4a (PrepPci.cmpAx 8) :=
  ⟨PrepPci.cmpAx_ok _, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip209234 : Site 0x209234 (cmp16ImmX 0x41 0xf9 4) :=
  ⟨cmp16ImmX_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip209239 : Site 0x209239 (Form.jcc 7 0xd7) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip20923b : Site 0x20923b (ProcRecovery.movzx16X 0x45 0xc1) :=
  ⟨ProcRecovery.movzx16X_ok _ _ (by unfold RexNoWPrefix; decide) rfl, ProcRecovery.movzx16X_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip20923f : Site 0x20923f (Form.xor32 0xf6) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip209241 : Site 0x209241 (bt32X 0x45 0xc5) :=
  ⟨bt32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip209245 : Site 0x209245 (Form.jcc 3 0xcb) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip209247 : Site 0x209247 (cmp16ImmX 0x41 0xf9 1) :=
  ⟨cmp16ImmX_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip20924c : Site 0x20924c (Form.jcc 4 0xc4) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip20924e : Site 0x20924e (PrepMap.test32X 0x45 0xc0) :=
  ⟨PrepMap.test32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip209251 : Site 0x209251 (Form.jcc 5 0x0e) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip209253 : Site 0x209253 (PrepPci.shl32 0xe7 6) :=
  ⟨PrepPci.shl32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip209265 : Site 0x209265 (PrepCert.Form.immByteX 0x40 0xb6 1) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.immByteX_raw 0x40 0xb6 1 (by unfold RexPrefix; decide) (by decide)), Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip20937c : Site 0x20937c (cmp16ImmX 0x41 0xf9 4) :=
  ⟨cmp16ImmX_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip209381 : Site 0x209381 (Form.jcc 7 0xd7) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip209383 : Site 0x209383 (ProcRecovery.movzx16X 0x45 0xc1) :=
  ⟨ProcRecovery.movzx16X_ok _ _ (by unfold RexNoWPrefix; decide) rfl, ProcRecovery.movzx16X_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip209387 : Site 0x209387 (Form.xor32 0xf6) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip209389 : Site 0x209389 (bt32X 0x45 0xc5) :=
  ⟨bt32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip20938d : Site 0x20938d (Form.jcc 3 0xcb) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip20938f : Site 0x20938f (cmp16ImmX 0x41 0xf9 1) :=
  ⟨cmp16ImmX_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip209394 : Site 0x209394 (Form.jcc 4 0xc4) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip209396 : Site 0x209396 (PrepMap.test32X 0x45 0xc0) :=
  ⟨PrepMap.test32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip209399 : Site 0x209399 (Form.jcc 5 0x0e) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip20939b : Site 0x20939b (PrepPci.shl32 0xe7 6) :=
  ⟨PrepPci.shl32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip2093ad : Site 0x2093ad (PrepCert.Form.immByteX 0x40 0xb6 1) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.immByteX_raw 0x40 0xb6 1 (by unfold RexPrefix; decide) (by decide)), Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip2099fa : Site 0x2099fa (PrepPci.notEax) :=
  ⟨PrepPci.notEax_ok, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip209c71 : Site 0x209c71 (ProcRecovery.movzx16 0xcb) :=
  ⟨ProcRecovery.movzx16_ok _ rfl, ProcRecovery.movzx16_local _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip209ca8 : Site 0x209ca8 (cmp16 0xd8) :=
  ⟨cmp16_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip209cd8 : Site 0x209cd8 (Form.imm32 0xb9 0xffffffff) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip209cdd : Site 0x209cdd (PrepPci.cmpAx 0x58) :=
  ⟨PrepPci.cmpAx_ok _, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip209d9f : Site 0x209d9f (PrepPci.testAl 0x20) :=
  ⟨PrepPci.testAl_ok _, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip209dac : Site 0x209dac (andAl 0xfe) :=
  ⟨andAl_ok _, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip209e0c : Site 0x209e0c (ProcRecovery.movzx16 0xc0) :=
  ⟨ProcRecovery.movzx16_ok _ rfl, ProcRecovery.movzx16_local _,
    by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.EntryRestore.Nic
