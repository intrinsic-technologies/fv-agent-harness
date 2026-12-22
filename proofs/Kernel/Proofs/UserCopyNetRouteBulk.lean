import Kernel.Proofs.UserCopyNetRouteLoop

namespace Kernel.Proofs.Direct.SlotModel.StackOnly.CopyRoute
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

network_copy_rule UserCopy.saveAt
network_copy_rule UserCopy.save
network_copy_rule UserCopy.restoreAt
network_copy_rule UserCopy.restore
network_copy_rule UserCopy.Bulk.header
network_copy_rule UserCopy.Bulk.enter
network_copy_rule UserCopy.Bulk.add
network_copy_rule UserCopy.Bulk.finish
network_copy_rule UserCopy.Bulk.overflow
network_copy_rule UserCopy.Bulk.setup
network_copy_rule UserCopy.Bulk.test
network_copy_rule UserCopy.Bulk.zero
network_copy_rule UserCopy.Bulk.checkCall
network_copy_rule UserCopy.Bulk.checkResult
network_copy_rule UserCopy.smallMask
network_copy_rule UserCopy.hugeMask
network_copy_rule UserCopy.Leaf.enter
network_copy_rule UserCopy.Leaf.choose
network_copy_rule UserCopy.Leaf.finish
network_copy_rule UserCopy.Leaf.probe
network_copy_rule UserCopy.Leaf.advance
network_copy_rule UserCopy.Leaf.passed
network_copy_rule UserCopy.Leaf.Cursor.probe
network_copy_rule UserCopy.Leaf.After.advance
network_copy_rule UserCopy.Leaf.After.fail
network_copy_rule UserCopy.Leaf.After.done
network_copy_rule UserCopy.Leaf.scan_frame
network_copy_rule UserCopy.Leaf.small_table
network_copy_rule UserCopy.Leaf.capacity
network_copy_rule UserCopy.Leaf.lower
network_copy_rule UserCopy.Leaf.upper
network_copy_rule UserCopy.Leaf.large_table
network_copy_rule UserCopy.Leaf.align
network_copy_rule UserCopy.Leaf.Aligned.cursor
network_copy_rule UserCopy.Leaf.prepare
network_copy_rule UserCopy.Leaf.check_table
network_copy_rule UserCopy.Leaf.reject
network_copy_rule UserCopy.Leaf.check_upper
network_copy_rule UserCopy.Leaf.check_large
network_copy_rule UserCopy.Leaf.check_high
network_copy_rule UserCopy.Leaf.check_leaves
network_copy_rule UserCopy.Bulk.preflight
network_copy_rule UserCopy.Bulk.Preflight.reject
network_copy_rule UserCopy.Bulk.Preflight.start
network_copy_rule UserCopy.Bulk.rejected
network_copy_rule UserCopy.Bulk.empty
network_copy_rule UserCopy.Bulk.accepted

end Kernel.Proofs.Direct.SlotModel.StackOnly.CopyRoute
