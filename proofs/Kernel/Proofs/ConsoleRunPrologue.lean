import Kernel.Proofs.ConsoleRunReturn
import Kernel.Proofs.NicExecForms

namespace Kernel.Proofs.Direct.Console.Report
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

theorem ip20a130 : Site 0x20a130 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide),Form.push_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a131 : Site 0x20a131 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,Form.move_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip20a134 : Site 0x20a134 (Form.pushX 0x41 0x57) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20a136 : Site 0x20a136 (Form.pushX 0x41 0x56) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20a138 : Site 0x20a138 (Form.pushX 0x41 0x55) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20a13a : Site 0x20a13a (Form.pushX 0x41 0x54) :=
  ⟨Form.pushX_ok _ _ (by unfold RexPrefix; decide) (by decide),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20a13c : Site 0x20a13c (Form.push 0x53) :=
  ⟨Form.push_ok _ (by decide),Form.push_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a13d : Site 0x20a13d (Form.subImm32 0x48 0xec 0x118) :=
  ⟨Form.subImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.subImm32_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a144 : Site 0x20a144 (Form.lea 0x48 3 (.base 5 (.d32 0xfffffec0))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20a14b : Site 0x20a14b (Form.imm32 0xbe 0x20c479) :=
  ⟨Form.imm32_ok _ _ (by decide),Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a150 : Site 0x20a150 (Form.imm32 0xba 16) :=
  ⟨Form.imm32_ok _ _ (by decide),Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a155 : Site 0x20a155 (Form.move 0x48 0xdf) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,Form.move_local _ _,
    by decide +kernel,by intro s t; rfl⟩

def save (x : View) : Ram :=
  memStore (memStore (memStore (memStore (memStore (memStore x.ram
    0x123fe80 x.regs[5]) 0x123fe78 x.regs[15]) 0x123fe70 x.regs[14])
    0x123fe68 x.regs[13]) 0x123fe60 x.regs[12]) 0x123fe58 x.regs[3]

theorem save_frame (x : View) : Frame (fun p => ¬ Window 0x123fe58 48 p) x.ram (save x) := by
  direct_frame [save]

theorem saved {x : View} (ret : memLoad x.ram 0x123fe88 64 = 0x208f12) :
    Saved x.regs (save x) := by
  constructor <;> direct_readback [save]
  exact ret

structure Banner (x y : View) : Prop where
  pc : y.pc = 0x20a158
  sp : y.regs[4] = 0x123fd40
  bp : y.regs[5] = 0x123fe80
  start : y.regs[3] = 0x123fd40
  dst : y.regs[7] = 0x123fd40
  src : y.regs[6] = 0x20c479
  len : y.regs[2] = bump 16
  ram : y.ram = save x
  stack : Saved x.regs y.ram

theorem prologue {x : View} (pc : x.pc = 0x20a130) (sp : x.regs[4] = 0x123fe88)
    (ret : memLoad x.ram 0x123fe88 64 = 0x208f12) :
    NicExec.GuardCert 12 x (Banner x) := by
  apply NicExec.GuardCert.atPc pc
  guard_step ip20a130 with [sp]
  · direct_guard [sp]
  guard_step ip20a131 with [sp]
  guard_step ip20a134 with [sp]
  · direct_guard [sp]
  guard_step ip20a136 with [sp]
  · direct_guard [sp]
  guard_step ip20a138 with [sp]
  · direct_guard [sp]
  guard_step ip20a13a with [sp]
  · direct_guard [sp]
  guard_step ip20a13c with [sp]
  · direct_guard [sp]
  guard_step ip20a13d with [Form.subImm32,Form.sub_value]
  guard_step ip20a144 with []
  console_read ip20a14b
  console_read ip20a150
  console_read ip20a155
  refine .done ⟨rfl,?_,?_,?_,?_,?_,?_,rfl,saved ret⟩
  all_goals simp <;> rfl

end Kernel.Proofs.Direct.Console.Report
