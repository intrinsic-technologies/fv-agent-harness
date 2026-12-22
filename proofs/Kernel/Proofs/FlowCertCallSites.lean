import Kernel.Proofs.DirectBytes
import Kernel.Proofs.NicExecForms

namespace Kernel.Proofs.Direct.FlowCert
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip208e75 : Site 0x208e75 (Form.legacyStoreImm8 (.base 5 (.d32 0xffffff4a)) 8) :=
  ⟨Form.legacyStoreImm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.legacyStoreImm8_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208e7c : Site 0x208e7c (Form.legacyStoreImm8 (.base 5 (.d32 0xffffff59)) 1) :=
  ⟨Form.legacyStoreImm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.legacyStoreImm8_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209fc3 : Site 0x209fc3 (Form.storeImm 0x48 (.base 5 (.d8 0xb0)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209fcb : Site 0x209fcb (Form.storeImm 0x48 (.base 5 (.d8 0xe8)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209fd3 : Site 0x209fd3 (Form.storeImm 0x48 (.base 5 (.d8 0xe0)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209fdb : Site 0x209fdb (Form.storeImm 0x48 (.base 5 (.d8 0xd8)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209fe3 : Site 0x209fe3 (Form.storeImm 0x48 (.base 5 (.d8 0xd0)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209feb : Site 0x209feb (Form.storeImm 0x48 (.base 5 (.d8 0xc8)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209ff3 : Site 0x209ff3 (Form.storeImm 0x48 (.base 5 (.d8 0xc0)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209ffb : Site 0x209ffb (Form.storeImm 0x48 (.base 5 (.d8 0xb8)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20a003 : Site 0x20a003 (Form.legacyStoreImm16 (.base 5 (.d8 0xb2)) 0x409) :=
  ⟨Form.legacyStoreImm16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.legacyStoreImm16_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20a009 : Site 0x20a009 (Form.legacyStoreImm8 (.base 5 (.d8 0xc1)) 0xc) :=
  ⟨Form.legacyStoreImm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.legacyStoreImm8_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20a00d : Site 0x20a00d (Form.legacyStoreImm32 (.base 5 (.d8 0xb4)) 0x200) :=
  ⟨Form.legacyStoreImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.legacyStoreImm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20a014 : Site 0x20a014 (Form.storeImm 0x48 (.base 5 (.d8 0xb8)) 0x1609000) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20a01c : Site 0x20a01c (Form.imm64 0x48 0xb8 0xffffffff00000007) :=
  ⟨Form.imm64_ok _ _ _ (by unfold RexWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20a026 : Site 0x20a026 (Form.store64 0x48 0 (.base 5 (.d8 0xc8))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20a02a : Site 0x20a02a (Form.lea 0x48 7 (.base 5 (.d8 0xb0))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20a02e : Site 0x20a02e (Form.lea 0x48 6 (.base 5 (.d32 0xffffff70))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20a035 : Site 0x20a035 (Form.imm32 0xba 0xb2d05e00) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20a03a : Site 0x20a03a (Form.imm32 0xb9 0x17d78400) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20a03f : Site 0x20a03f (Form.call 0xfffffd2c) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.FlowCert
