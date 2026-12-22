import Kernel.Proofs.SysTransitionAbi

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {i : Fin 16} {x y : View} {ret : Addr}

def invalid : Addr := 0xffffffffffffffea
def buffer (x : View) : Addr := SysTransition.saved x 0x248
def count (x : View) : Addr := SysTransition.saved x 0x250
def timeout (x : View) : Addr := SysTransition.saved x 0x258

theorem ip208680 : Site 0x208680 (Form.signed32 0x48 0xc0 0xffffffea) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip208687 : Site 0x208687 (Form.compare8 0x48 0xfa 32) :=
  ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.compare8_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20868b : Site 0x20868b (Form.jcc32 7 0x234) :=
  ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2088c5 : Site 0x2088c5 Form.ret :=
  ⟨Form.ret_ok,Form.ret_local,by decide +kernel,by intro s t; rfl⟩

theorem args (h : SysTransition.Handler x 30 ret y) :
    y.regs[6] = buffer x ∧ y.regs[2] = count x ∧ y.regs[1] = timeout x ∧
    y.regs[4] = x.regs[4] ∧ y.regs[7] = x.regs[7] :=
  ⟨(h.args 0).2.1,(h.args 0).2.2.1,(h.args 0).2.2.2.1,
    h.keep 4 (by decide) (by decide),h.keep 7 (by decide) (by decide)⟩

structure Sized (x y : View) : Prop where
  pc : y.pc = if 32 < x.regs[2].toNat then 0x2088c5 else 0x208691
  ax : y.regs[0] = invalid
  keep : KeepsRegs [0] x.regs y.regs
  ram : y.ram = x.ram

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll
