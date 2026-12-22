import Kernel.Proofs.PrepCopyPipeForms
import Kernel.Proofs.ScheduleRunMode
import Kernel.Proofs.IngressRunSlotRegs
import Kernel.Proofs.UserMapRunSlotVaSites
import Kernel.Proofs.IngressRunLogic
import Kernel.Proofs.LoaderBoundaryPid
import Kernel.Proofs.RandomRunSlotCore

namespace Kernel.Proofs.Direct.SlotModel.PrepCopyPipe
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem
  Kernel.Proofs.Direct.SlotModel.LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip2025fe : Site 0x2025fe (Form.lea 0x4d 4 (.base 13 (.d32 0x212970))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202605 : Site 0x202605 (Direct.RandomRun.load32X 0x41 0 (.base 13 (.d32 0x21296c))) :=
  ⟨RandomRun.load32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.RandomRun.load32X_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20260c : Site 0x20260c (Form.xor32 0xc9) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20260e : Site 0x20260e (Form.nop2) :=
  ⟨Form.nop2_ok, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202610 : Site 0x202610 (Direct.PrepMap.lea32 2 (.sib 0 (some 1) 0 .none)) :=
  ⟨PrepMap.lea32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip202613 : Site 0x202613 (Direct.PrepMemory.andImm32 0xe2 0xfff) :=
  ⟨PrepMemory.andImm32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip202619 : Site 0x202619 (read8X 0x41 2 (.sib 13 (some 2) 0 (.d32 0x212978))) :=
  ⟨read8X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    read8X_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202622 : Site 0x202622 (Form.store8 2 (.base 1 (.d32 0x629980))) :=
  ⟨Form.store8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl (by decide), Form.store8_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202628 : Site 0x202628 (Form.inc64 0x48 0xc1) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20262b : Site 0x20262b (Form.cmp64 0x48 0xcb) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20262e : Site 0x20262e (Form.jcc 5 0xe0) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202630 : Site 0x202630 (Form.imm32 0xba 0x629980) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202635 : Site 0x202635 (Form.move 0x4c 0xff) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202638 : Site 0x202638 (Form.move 0x4c 0xf6) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20263b : Site 0x20263b (Form.move 0x48 0xd9) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20264f : Site 0x20264f (Direct.RandomRun.load32X 0x41 0 (.sib 12 none 0 (.d8 0xfc))) :=
  ⟨RandomRun.load32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.RandomRun.load32X_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202654 : Site 0x202654 (Direct.PrepMap.add32 0xd8) :=
  ⟨PrepMap.add32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip202656 : Site 0x202656 (Direct.PrepPci.andEax 0xfff) :=
  ⟨PrepPci.andEax_ok _,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20265b : Site 0x20265b (Form.store32X 0x41 0 (.sib 12 none 0 (.d8 0xfc))) :=
  ⟨Form.store32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202660 : Site 0x202660 (subMem32 0x41 3 (.sib 12 none 0 .none)) :=
  ⟨subMem32_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    subMem32_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202664 : Site 0x202664 (Form.jmp32 0x92) :=
  ⟨Form.jmp32_ok _, Form.jmp32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202872 : Site 0x202872 (Form.lea 0x49 0 (.base 14 (.d32 0x212970))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip202879 : Site 0x202879 (Form.load32 1 (.base 0 .none)) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20287b : Site 0x20287b (Direct.RandomRun.load32X 0x41 2 (.base 14 (.d32 0x21296c))) :=
  ⟨RandomRun.load32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.RandomRun.load32X_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip202882 : Site 0x202882 (Direct.PrepMap.add32 0xca) :=
  ⟨PrepMap.add32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip202884 : Site 0x202884 (Form.xor32 0xf6) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202886 : Site 0x202886 (Form.nop [0x66,0x2e] (.sib 0 (some 0) 0 (.d32 0))) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.nop_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202890 : Site 0x202890 (Form.read8 7 (.base 6 (.d32 0x629980))) :=
  ⟨Form.read8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.read8_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202897 : Site 0x202897 (Direct.PrepMap.lea32X 0x44 0 (.sib 2 (some 6) 0 .none)) :=
  ⟨PrepMap.lea32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20289b : Site 0x20289b (Direct.IngressFilter.andImm32X 0x41 0xe0 0xfff) :=
  ⟨IngressFilter.andImm32X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2028a2 : Site 0x2028a2 (Form.store8X 0x43 7 (.sib 14 (some 8) 0 (.d32 0x212978))) :=
  ⟨Form.store8X_ok _ _ _ (by unfold RexPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store8X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2028aa : Site 0x2028aa (Form.inc64 0x48 0xc6) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2028ad : Site 0x2028ad (Form.cmp64 0x48 0xf3) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip2028b0 : Site 0x2028b0 (Form.jcc 5 0xde) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2028b2 : Site 0x2028b2 (Direct.PrepMap.add32 0xd9) :=
  ⟨PrepMap.add32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2028b4 : Site 0x2028b4 (Form.store32 1 (.base 0 .none)) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2028b6 : Site 0x2028b6 (Form.move 0x48 0xd8) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.PrepCopyPipe
