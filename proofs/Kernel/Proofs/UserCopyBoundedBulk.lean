import Kernel.Proofs.UserCopyBoundedLoop
import Kernel.Proofs.UserCopyRunSlotBulk
import Kernel.Proofs.ColdTrace
import Kernel.Proofs.ResumeRoundTrip

namespace Kernel.Proofs.Direct.SlotModel.Bounded
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace UserCopy.Bulk
open Kernel.Proofs.Direct.UserCopy.Bulk (kind)
structure Caller (W : Addr → Prop) (wr : Bool) (s ret : Addr) (x : View) : Prop where
  pc : x.pc = (kind wr).entry
  sp : x.regs[4] = s+72
  stack : Inside (Wide W) s 80
  fetch : memLoad x.ram (s+72) 64 = ret
  target : ret.toNat < 2^30
end UserCopy.Bulk

bounded_copy_rule UserCopy.saveAt using stores
bounded_copy_rule UserCopy.save using wide
bounded_copy_rule UserCopy.saved_frame using wide
bounded_copy_rule UserCopy.saved_words using wide
bounded_copy_rule UserCopy.Words.frame using wide
bounded_copy_rule UserCopy.restoreAt using wide
bounded_copy_rule UserCopy.restore using wide
bounded_copy_rule UserCopy.Bulk.Caller.upper using wide
bounded_copy_rule UserCopy.Bulk.Caller.words using wide
bounded_copy_rule UserCopy.Bulk.header using wide
bounded_copy_rule UserCopy.Bulk.enter using wide
bounded_copy_rule UserCopy.Bulk.add using stores
bounded_copy_rule UserCopy.Bulk.finish using wide
bounded_copy_rule UserCopy.Bulk.fault_words using wide
bounded_copy_rule UserCopy.Bulk.fault_frame using wide
bounded_copy_rule UserCopy.Bulk.overflow using wide
bounded_copy_rule UserCopy.Bulk.setup using stores
bounded_copy_rule UserCopy.Bulk.test using wide
bounded_copy_rule UserCopy.Bulk.init_frame using wide
bounded_copy_rule UserCopy.Bulk.init_slot using wide
bounded_copy_rule UserCopy.Bulk.zero using wide
bounded_copy_rule UserCopy.Bulk.checkCall using plain
bounded_copy_rule UserCopy.Bulk.checkResult using plain
end Kernel.Proofs.Direct.SlotModel.Bounded
