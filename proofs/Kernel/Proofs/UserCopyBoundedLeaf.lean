import Kernel.Proofs.UserCopyBoundedBulk
import Kernel.Proofs.UserCopyRunSlotUAccess

namespace Kernel.Proofs.Direct.SlotModel.Bounded
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

bounded_copy_rule UserCopy.smallMask using plain
bounded_copy_rule UserCopy.hugeMask using plain

namespace UserCopy.Leaf

structure Caller (W : Addr → Prop) (s ret : Addr) (x : View) : Prop where
  pc : x.pc = 0x207d00
  sp : x.regs[4] = s+8
  stack : Inside (Workspace W) s 16
  fetch : memLoad x.ram (s+8) 64 = ret
  target : ret.toNat < 2^30

structure Request (W : Addr → Prop) (m : Ram) (wr : Bool) (i : Fin 16) (va stop s ret : Addr) (x : View) : Prop
    extends Caller W s ret x where
  index : x.regs[7] = bump i.val
  start : x.regs[6] = va
  last : x.regs[2] = stop
  write : Direct.UserCopy.Leaf.mode x = wr
  data : Direct.UserMap.LayoutWords x.ram
  frame : Frame (SlotInit.pages i) m x.ram
  lo : 0x1220000 ≤ s.toNat
  hi : s.toNat+16 ≤ 0x123fff8
end UserCopy.Leaf

bounded_copy_rule UserCopy.Leaf.Caller.read using plain
bounded_copy_rule UserCopy.Leaf.Caller.frame using plain
bounded_copy_rule UserCopy.Leaf.enter using plain
bounded_copy_rule UserCopy.Leaf.choose using plain
bounded_copy_rule UserCopy.Leaf.finish using plain
bounded_copy_rule UserCopy.Leaf.probe using plain
bounded_copy_rule UserCopy.Leaf.advance using plain
bounded_copy_rule UserCopy.Leaf.passed using plain
bounded_copy_rule UserCopy.Leaf.Cursor.probe using plain
bounded_copy_rule UserCopy.Leaf.After.advance using plain
bounded_copy_rule UserCopy.Leaf.After.fail using plain
bounded_copy_rule UserCopy.Leaf.After.done using plain
bounded_copy_rule UserCopy.Leaf.scan_frame using plain
bounded_copy_rule UserCopy.Leaf.small_table using plain
bounded_copy_rule UserCopy.Leaf.capacity using plain
bounded_copy_rule UserCopy.Leaf.lower using plain
bounded_copy_rule UserCopy.Leaf.upper using plain
bounded_copy_rule UserCopy.Leaf.large_table using plain
bounded_copy_rule UserCopy.Leaf.align using plain
bounded_copy_rule UserCopy.Leaf.Aligned.cursor using plain
bounded_copy_rule UserCopy.Leaf.prepare using plain
bounded_copy_rule UserCopy.Leaf.Request.saved using plain
bounded_copy_rule UserCopy.Leaf.Request.layout using plain
bounded_copy_rule UserCopy.Leaf.Request.bounds using plain
bounded_copy_rule UserCopy.Leaf.check_table using plain
bounded_copy_rule UserCopy.Leaf.reject using plain
bounded_copy_rule UserCopy.Leaf.check_upper using plain
bounded_copy_rule UserCopy.Leaf.check_large using plain
bounded_copy_rule UserCopy.Leaf.check_high using plain
bounded_copy_rule UserCopy.Leaf.check_leaves using plain

namespace UserCopy.Bulk

structure Request (W : Addr → Prop) (m : Ram) (wr : Bool) (i : Fin 16) (va len s ret : Addr) (x : View) : Prop
    extends Caller W wr s ret x where
  procArg : x.regs[7] = Transport.proc KernelLinkMap.pinned i
  start : Direct.UserCopy.Bulk.user wr x = va
  size : x.regs[1] = len
  data : Direct.UserMap.LayoutWords x.ram
  frame : Frame (SlotInit.pages i) m x.ram
  lo : 0x1220010 ≤ s.toNat
  hi : s.toNat+80 ≤ 0x123fff8
  area : Inside (Workspace W) (s-16) 16

end UserCopy.Bulk

bounded_copy_rule UserCopy.Bulk.Request.lower using plain

bounded_copy_rule UserCopy.Bulk.Request.callArea using plain
bounded_copy_rule UserCopy.Bulk.Called.frame using plain
bounded_copy_rule UserCopy.Bulk.Called.scratchFrame using plain
bounded_copy_rule UserCopy.Bulk.Request.leaf using plain
bounded_copy_rule UserCopy.Bulk.Checked.returned using wide
bounded_copy_rule UserCopy.Bulk.preflight using plain
bounded_copy_rule UserCopy.Bulk.Request.extend using plain
bounded_copy_rule UserCopy.Bulk.Preflight.reject using plain
bounded_copy_rule UserCopy.Bulk.Preflight.start using plain
bounded_copy_rule UserCopy.Bulk.rejected using plain
bounded_copy_rule UserCopy.Bulk.empty using plain
bounded_copy_rule UserCopy.Bulk.accepted using plain

end Kernel.Proofs.Direct.SlotModel.Bounded
