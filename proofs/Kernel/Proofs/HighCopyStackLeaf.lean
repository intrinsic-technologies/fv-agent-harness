import Kernel.Proofs.HighCopyStackBulk
import Kernel.Proofs.UserCopyRunSlotUAccess

namespace Kernel.Proofs.Direct.SlotModel.StackOnly
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

highcopy_stack_rule UserCopy.smallMask
highcopy_stack_rule UserCopy.hugeMask

namespace UserCopy.Leaf

structure Caller (s ret : Addr) (x : View) : Prop where
  pc : x.pc = 0x207d00
  sp : x.regs[4] = s+8
  stack : Inside Workspace s 16
  fetch : memLoad x.ram (s+8) 64 = ret
  target : ret.toNat < 2^30

structure Request (m : Ram) (wr : Bool) (i : Fin 16) (va stop s ret : Addr) (x : View) : Prop
    extends Caller s ret x where
  index : x.regs[7] = bump i.val
  start : x.regs[6] = va
  last : x.regs[2] = stop
  write : Direct.UserCopy.Leaf.mode x = wr
  data : Direct.UserMap.LayoutWords x.ram
  frame : Frame (SlotInit.pages i) m x.ram
  lo : 0x1220000 ≤ s.toNat
  hi : s.toNat+16 ≤ 0x123fff8
end UserCopy.Leaf

highcopy_stack_rule UserCopy.Leaf.Caller.read
highcopy_stack_rule UserCopy.Leaf.Caller.frame
highcopy_stack_rule UserCopy.Leaf.enter
highcopy_stack_rule UserCopy.Leaf.choose
highcopy_stack_rule UserCopy.Leaf.finish
highcopy_stack_rule UserCopy.Leaf.probe
highcopy_stack_rule UserCopy.Leaf.advance
highcopy_stack_rule UserCopy.Leaf.passed
highcopy_stack_rule UserCopy.Leaf.Cursor.probe
highcopy_stack_rule UserCopy.Leaf.After.advance
highcopy_stack_rule UserCopy.Leaf.After.fail
highcopy_stack_rule UserCopy.Leaf.After.done
highcopy_stack_rule UserCopy.Leaf.scan_frame
highcopy_stack_rule UserCopy.Leaf.scan
highcopy_stack_rule UserCopy.Leaf.small_table
highcopy_stack_rule UserCopy.Leaf.capacity
highcopy_stack_rule UserCopy.Leaf.lower
highcopy_stack_rule UserCopy.Leaf.upper
highcopy_stack_rule UserCopy.Leaf.large_table
highcopy_stack_rule UserCopy.Leaf.align
highcopy_stack_rule UserCopy.Leaf.Aligned.cursor
highcopy_stack_rule UserCopy.Leaf.prepare
highcopy_stack_rule UserCopy.Leaf.Request.saved
highcopy_stack_rule UserCopy.Leaf.Request.layout
highcopy_stack_rule UserCopy.Leaf.Request.bounds
highcopy_stack_rule UserCopy.Leaf.check_table
highcopy_stack_rule UserCopy.Leaf.reject
highcopy_stack_rule UserCopy.Leaf.check_upper
highcopy_stack_rule UserCopy.Leaf.check_large
highcopy_stack_rule UserCopy.Leaf.check_high
highcopy_stack_rule UserCopy.Leaf.check_leaves

namespace UserCopy.Bulk

structure Request (m : Ram) (wr : Bool) (i : Fin 16) (va len s ret : Addr) (x : View) : Prop
    extends Caller wr s ret x where
  procArg : x.regs[7] = Transport.proc KernelLinkMap.pinned i
  start : Direct.UserCopy.Bulk.user wr x = va
  size : x.regs[1] = len
  data : Direct.UserMap.LayoutWords x.ram
  frame : Frame (SlotInit.pages i) m x.ram
  lo : 0x1220010 ≤ s.toNat
  hi : s.toNat+80 ≤ 0x123fff8

end UserCopy.Bulk

highcopy_stack_rule UserCopy.Bulk.Request.lower

theorem UserCopy.Bulk.Request.area {m : Ram} {wr : Bool} {i : Fin 16}
    {va len s ret : Addr} {x : View} (h : UserCopy.Bulk.Request m wr i va len s ret x) :
    Inside Workspace (s-16) 16 := by
  have := h.lower.1
  have := h.lo
  have := h.hi
  exact ⟨by omega,by omega,fun p a b => by unfold Workspace; omega⟩

highcopy_stack_rule UserCopy.Bulk.Request.callArea
highcopy_stack_rule UserCopy.Bulk.Called.frame
highcopy_stack_rule UserCopy.Bulk.Called.scratchFrame
highcopy_stack_rule UserCopy.Bulk.Request.leaf
highcopy_stack_rule UserCopy.Bulk.Checked.returned
highcopy_stack_rule UserCopy.Bulk.preflight
highcopy_stack_rule UserCopy.Bulk.Request.extend
highcopy_stack_rule UserCopy.Bulk.Preflight.reject
highcopy_stack_rule UserCopy.Bulk.Preflight.start
highcopy_stack_rule UserCopy.Bulk.rejected
highcopy_stack_rule UserCopy.Bulk.empty
highcopy_stack_rule UserCopy.Bulk.accepted

end Kernel.Proofs.Direct.SlotModel.StackOnly
