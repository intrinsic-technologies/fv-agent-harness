import Kernel.Proofs.HighCopyStackLoop
import Kernel.Proofs.UserCopyRunSlotBulk

namespace Kernel.Proofs.Direct.SlotModel.StackOnly
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace UserCopy.Bulk
open Kernel.Proofs.Direct.UserCopy.Bulk (kind)
structure Caller (wr : Bool) (s ret : Addr) (x : View) : Prop where
  pc : x.pc = (kind wr).entry
  sp : x.regs[4] = s+72
  stack : Inside Workspace s 80
  fetch : memLoad x.ram (s+72) 64 = ret
  target : ret.toNat < 2^30
end UserCopy.Bulk

highcopy_stack_rule UserCopy.saveAt
highcopy_stack_rule UserCopy.save
highcopy_stack_rule UserCopy.saved_frame
highcopy_stack_rule UserCopy.saved_words
highcopy_stack_rule UserCopy.Words.frame
highcopy_stack_rule UserCopy.restoreAt
highcopy_stack_rule UserCopy.restore
highcopy_stack_rule UserCopy.Bulk.Caller.upper
highcopy_stack_rule UserCopy.Bulk.Caller.words
highcopy_stack_rule UserCopy.Bulk.header
highcopy_stack_rule UserCopy.Bulk.enter
highcopy_stack_rule UserCopy.Bulk.add
highcopy_stack_rule UserCopy.Bulk.finish
highcopy_stack_rule UserCopy.Bulk.fault_words
highcopy_stack_rule UserCopy.Bulk.fault_frame
highcopy_stack_rule UserCopy.Bulk.overflow
highcopy_stack_rule UserCopy.Bulk.setup
highcopy_stack_rule UserCopy.Bulk.test
highcopy_stack_rule UserCopy.Bulk.init_frame
highcopy_stack_rule UserCopy.Bulk.init_slot
highcopy_stack_rule UserCopy.Bulk.zero
highcopy_stack_rule UserCopy.Bulk.checkCall
highcopy_stack_rule UserCopy.Bulk.checkResult
end Kernel.Proofs.Direct.SlotModel.StackOnly
