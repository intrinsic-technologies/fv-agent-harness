import Kernel.Proofs.UserCopyRunStack

namespace Kernel.Proofs.Direct.RandomRun
open Kernel.Spec
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem syscallSave : UserCopy.SaveSites 0x206bc0 := by constructor <;> decide +kernel
theorem syscallPop : UserCopy.PopSites 0x206d03 := by constructor <;> decide +kernel
theorem blockSave : UserCopy.SaveSites 0x2068c0 := by constructor <;> decide +kernel
theorem blockPop : UserCopy.PopSites 0x206bae := by constructor <;> decide +kernel

theorem syscallStack : Inside Workspace 0x123fee8 56 := by direct_bounds
theorem blockStack : Inside Workspace 0x123fe68 56 := by direct_bounds

structure Caller (x : View) : Prop where
  pc : x.pc = 0x206bc0
  sp : x.regs[4] = 0x123ff18
  target : X86Proofs.memLoad x.ram 0x123ff18 64 = 0x200cae

structure Returned (x y : View) : Prop where
  pc : y.pc = 0x200cae
  sp : y.regs[4] = 0x123ff20
  bx : y.regs[3] = x.regs[3]
  bp : y.regs[5] = x.regs[5]
  r12 : y.regs[12] = x.regs[12]
  r13 : y.regs[13] = x.regs[13]
  r14 : y.regs[14] = x.regs[14]
  r15 : y.regs[15] = x.regs[15]

theorem saveCaller {x : View} (h : Caller x) : Cert 7 x (UserCopy.Pushed 0x206bc0 0x123fee8 x) :=
  UserCopy.saveAt syscallSave h.pc h.sp syscallStack

theorem saveBlock {x : View} (pc : x.pc = 0x2068c0) (sp : x.regs[4] = 0x123fe98) :
    Cert 7 x (UserCopy.Pushed 0x2068c0 0x123fe68 x) :=
  UserCopy.saveAt blockSave pc sp blockStack

end Kernel.Proofs.Direct.RandomRun
