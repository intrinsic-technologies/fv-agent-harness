import Kernel.Proofs.DirectExtra

namespace Kernel.Proofs.Direct.UserImage
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip20bd7d : Site 0x20bd7d (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bd7f : Site 0x20bd7f (Form.jmp8 7) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bd81 : Site 0x20bd81 (Form.signed32 0x48 0xc0 0xfffffff4) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bd88 : Site 0x20bd88 (Form.add8 0x48 0xc4 0x28) :=
  ⟨Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.add8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

macro "image_accept " "[" _args:term,* "]" : tactic => `(tactic|
  (direct_step ip20bd7d
   direct_jump ip20bd7f to 0x20bd88))

macro "image_reject " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip20bd81 with [$args,*]))

macro "image_unwind " "[" _args:term,* "]" : tactic => `(tactic|
  (direct_step ip20bd88))

end Kernel.Proofs.Direct.UserImage
