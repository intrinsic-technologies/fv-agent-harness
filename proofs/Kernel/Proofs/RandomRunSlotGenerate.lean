import Kernel.Proofs.RandomRunSlotMix
import Kernel.Proofs.RandomRunSlotCalls
import Kernel.Proofs.NetRunLegacy
import Kernel.Proofs.UserCopyRunSlotStack

namespace Kernel.Proofs.Direct.SlotModel.RandomRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem blockStack : Inside Workspace 0x123fe68 56 := by slot_guard []
theorem syscallStack : Inside Workspace 0x123fee8 56 := by slot_guard []

slot_rule RandomRun.saveBlock
slot_rule RandomRun.saveCaller
slot_rule RandomRun.ip2068cd
slot_rule RandomRun.allocate
slot_rule RandomRun.beginBlock
slot_rule RandomRun.restoreBlock
slot_rule RandomRun.endBlock
slot_rule RandomRun.chacha20Block

theorem dataBlock {x : View} (pc : x.pc = 0x206c35) (sp : x.regs[4] = 0x123fea0)
    (ptr : x.regs[12] = 0x123fea0) :
    Cert 1459 x (fun y => Direct.RandomRun.AfterBlock x 0x206c4a x.regs[14] y ∧
      y.regs[14] = x.regs[14]+1) := by
  refine (invokeData pc sp ptr).bind (m := 1454) fun _ h => ?_
  exact (chacha20Block h.1.call).weaken fun _ block =>
    ⟨h.1.afterBlock block,block.r14.trans h.2⟩

slot_rule RandomRun.fillBlock
slot_rule RandomRun.fillMore
slot_rule RandomRun.fillLast
slot_rule RandomRun.fill
slot_rule RandomRun.keyBlock
slot_rule RandomRun.generate

end Kernel.Proofs.Direct.SlotModel.RandomRun
