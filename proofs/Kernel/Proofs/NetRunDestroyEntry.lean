import Kernel.Proofs.NetRunLegacy
import Kernel.Proofs.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Destroy
open X86.Machine X86Proofs Kernel.Spec
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

theorem ip20a050 : Site 0x20a050 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide),Form.push_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a051 : Site 0x20a051 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.move_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a054 : Site 0x20a054 (Form.subImm32 0x48 0xec 128) :=
  ⟨Form.subImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.subImm32_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a122 : Site 0x20a122 (Form.addImm32 0x48 0xc4 128) :=
  ⟨Form.addImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20a129 : Site 0x20a129 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide),Form.pop_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a12a : Site 0x20a12a Form.ret :=
  ⟨Form.ret_ok,Form.ret_local,by decide +kernel,by intro s t; rfl⟩

structure Begun (a : Addr) (x y : View) : Prop where
  pc : y.pc = 0x20a05b
  bp : y.regs[5] = a+64
  sp : y.regs[4] = a-64
  keep : KeepsRegs [4,5] x.regs y.regs
  push : y.ram = memStore x.ram (a+64) x.regs[5]

structure Returned (a bp ret : Addr) (x y : View) : Prop where
  pc : y.pc = ret
  restored : y.regs[5] = bp
  sp : y.regs[4] = a+80
  keep : KeepsRegs [4,5] x.regs y.regs
  ram : y.ram = x.ram

variable {x y : View} {a bp ret : Addr}

theorem finish_call (ip : x.pc = 0x20a122) (sp : x.regs[4] = a-64)
    (slot : Inside Inputs (a+64) 8) (stack : Inside Inputs (a+72) 8)
    (saved : memLoad x.ram (a+64) 64 = bp) (target : memLoad x.ram (a+72) 64 = ret)
    (low : ret.toNat < 2^30) : Cert 3 x (Returned a bp ret x) := by
  apply Cert.atPc ip
  slot_step ip20a122 with [sp,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  slot_step ip20a129 with [BitVec.add_assoc]
  · exact slot
  refine Cert.retTo ip20a12a ret low rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg] using stack
  · simpa [View.sp,View.reg] using target
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,rfl⟩
  · simpa [View.put] using saved
  · simp [View.put,View.sp,View.reg,BitVec.add_assoc]
  · intro j hj free
    simp at free
    simp [View.put,Ne.symm free.1,Ne.symm free.2]

end Kernel.Proofs.Direct.SlotModel.NetRun.Destroy
