import Kernel.Proofs.HighCopyIngressNetRxRouteLoop

namespace Kernel.Proofs.Direct.SlotModel.StackOnly.RxRoute
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

rx_route_rule UserCopy.saveAt
rx_route_rule UserCopy.save
rx_route_rule UserCopy.restoreAt
rx_route_rule UserCopy.restore
rx_route_rule UserCopy.Bulk.header
rx_route_rule UserCopy.Bulk.enter
rx_route_rule UserCopy.Bulk.add
rx_route_rule UserCopy.Bulk.finish
rx_route_rule UserCopy.Bulk.overflow
rx_route_rule UserCopy.Bulk.setup
rx_route_rule UserCopy.Bulk.test
rx_route_rule UserCopy.Bulk.zero
rx_route_rule UserCopy.Bulk.checkCall
rx_route_rule UserCopy.Bulk.checkResult
rx_route_rule UserCopy.smallMask
rx_route_rule UserCopy.hugeMask
rx_route_rule UserCopy.Leaf.enter
rx_route_rule UserCopy.Leaf.choose
rx_route_rule UserCopy.Leaf.finish
rx_route_rule UserCopy.Leaf.probe
rx_route_rule UserCopy.Leaf.advance
rx_route_rule UserCopy.Leaf.passed
rx_route_rule UserCopy.Leaf.Cursor.probe
rx_route_rule UserCopy.Leaf.After.advance
rx_route_rule UserCopy.Leaf.After.fail
rx_route_rule UserCopy.Leaf.After.done
rx_route_rule UserCopy.Leaf.scan_frame
rx_route_rule UserCopy.Leaf.small_table
rx_route_rule UserCopy.Leaf.capacity
rx_route_rule UserCopy.Leaf.lower
rx_route_rule UserCopy.Leaf.upper
rx_route_rule UserCopy.Leaf.large_table
rx_route_rule UserCopy.Leaf.align
rx_route_rule UserCopy.Leaf.Aligned.cursor
rx_route_rule UserCopy.Leaf.prepare
rx_route_rule UserCopy.Leaf.check_table
rx_route_rule UserCopy.Leaf.reject
rx_route_rule UserCopy.Leaf.check_upper
rx_route_rule UserCopy.Leaf.check_large
rx_route_rule UserCopy.Leaf.check_high
rx_route_rule UserCopy.Leaf.check_leaves
rx_route_rule UserCopy.Bulk.preflight
rx_route_rule UserCopy.Bulk.Preflight.reject
rx_route_rule UserCopy.Bulk.Preflight.start
rx_route_rule UserCopy.Bulk.rejected
rx_route_rule UserCopy.Bulk.empty
rx_route_rule UserCopy.Bulk.accepted

end Kernel.Proofs.Direct.SlotModel.StackOnly.RxRoute
