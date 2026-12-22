import Kernel.Proofs.DirectExtra

namespace Kernel.Proofs.Direct.UserImage
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip20bc02 : Site 0x20bc02 (Form.store64 0x48 6 (.base 5 (.d8 0xc0))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bc06 : Site 0x20bc06 (Form.lea 0x49 1 (.sib 12 none 0 (.d32 0x3000))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bc0e : Site 0x20bc0e (Form.move 0x48 0xca) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bc11 : Site 0x20bc11 (Form.shr64 0x48 0xea 0x20) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bc15 : Site 0x20bc15 (Form.add64 0x49 0xfc) :=
  ⟨Form.add64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bc18 : Site 0x20bc18 (Form.test64 0x48 0xd2) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bc1b : Site 0x20bc1b (Form.cmov64 0x4c 4 0xe1) :=
  ⟨Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bc1f : Site 0x20bc1f (Form.load64 0x48 6 (.abs (some 0) 3 0x20d120)) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bc27 : Site 0x20bc27 (Form.lea 0x48 1 (.base 6 (.d32 0x3000))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bc2e : Site 0x20bc2e (Form.move 0x48 0xca) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bc31 : Site 0x20bc31 (Form.shr64 0x48 0xea 0x20) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bc35 : Site 0x20bc35 (Form.store64 0x48 6 (.base 5 (.d8 0xd0))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bc39 : Site 0x20bc39 (Form.lea 0x4c 5 (.sib 6 (some 7) 0 .none)) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bc3d : Site 0x20bc3d (Form.test64 0x48 0xd2) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bc40 : Site 0x20bc40 (Form.cmov64 0x4c 4 0xe9) :=
  ⟨Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bc44 : Site 0x20bc44 (Form.load64 0x48 3 (.abs (some 0) 3 0x20d020)) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bc4f : Site 0x20bc4f (Form.store64 0x48 3 (.base 5 (.d8 0xc8))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bc53 : Site 0x20bc53 (Form.jmp8 0x1e) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _, by decide +kernel, by intro s t; rfl⟩

macro "image_src_small " "[" args:term,* "]" : tactic => `(tactic|
  (wide_step ip20bc02
   · direct_guard [$args,*]
   reg_step ip20bc06 with [$args,*]
   direct_step ip20bc0e
   reg_step ip20bc11 with [$args,*]
   reg_step ip20bc15 with [$args,*]
   reg_step ip20bc18 with [$args,*]
   reg_step ip20bc1b with [$args,*]))

macro "image_dst_small " "[" args:term,* "]" : tactic => `(tactic|
  (read_step ip20bc1f with [$args,*]
   · direct_guard [$args,*]
   reg_step ip20bc27 with [$args,*]
   direct_step ip20bc2e
   reg_step ip20bc31 with [$args,*]))

macro "image_dst_keep " "[" args:term,* "]" : tactic => `(tactic|
  (wide_step ip20bc35
   · direct_guard [$args,*]
   reg_step ip20bc39 with [$args,*]
   reg_step ip20bc3d with [$args,*]
   reg_step ip20bc40 with [$args,*]))

macro "image_dst_base " "[" args:term,* "]" : tactic => `(tactic|
  (read_step ip20bc44 with [$args,*]
   · direct_guard [$args,*]))

macro "image_dst_save " "[" args:term,* "]" : tactic => `(tactic|
  (wide_step ip20bc4f
   · direct_guard [$args,*]
   direct_jump ip20bc53 to 0x20bc73))

end Kernel.Proofs.Direct.UserImage
