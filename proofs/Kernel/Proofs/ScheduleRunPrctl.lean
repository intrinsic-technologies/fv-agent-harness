import Kernel.Proofs.FxStateDecode
import Kernel.Proofs.SlotModel

namespace Kernel.Proofs.Direct.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i n : Nat}
variable {b : PlatformState} {x y z : View} {pc v ret : Addr} {gs : Bool}

theorem ret_site (enc : Encoded pc [0xc3]) : SlotModel.Site pc Form.ret :=
  ⟨SlotModel.Form.ret_ok,Form.ret_local,enc,by intro s t; rfl⟩

theorem ip2074b4 : SlotModel.Site 0x2074b4 Form.ret := ret_site FxState.save_ret
theorem ip2074c4 : SlotModel.Site 0x2074c4 Form.ret := ret_site FxState.restore_ret
theorem ip2074ef : SlotModel.Site 0x2074ef Form.ret := ret_site encoded_return
theorem ip20751f : SlotModel.Site 0x20751f Form.ret := ret_site (by decide +kernel)
theorem ip207530 : SlotModel.Site 0x207530 Form.ret := ret_site (by decide +kernel)

structure Back (x : View) (ret : Addr) (y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = x.regs[4] + 8
  keep : KeepsRegs [4] x.regs y.regs
  ram : y.ram = x.ram

theorem ret_block (site : SlotModel.Site pc Form.ret) (rip : x.pc = pc)
    (sp : Inside Inputs x.regs[4] 8) (rd : memLoad x.ram x.regs[4] 64 = ret)
    (low : ret.toNat < 2^30) : SlotModel.Cert 1 x (Back x ret) := by
  refine SlotModel.Cert.retTo site ret low rip sp rd (.done ⟨rfl,?_,?_,rfl⟩)
  · simp [View.put,View.sp,View.reg]
  · intro j hj free
    simp at free
    simp [View.put,Ne.symm free]

end Kernel.Proofs.Direct.Schedule
