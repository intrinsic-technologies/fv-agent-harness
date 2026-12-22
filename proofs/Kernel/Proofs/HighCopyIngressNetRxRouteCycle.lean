import Kernel.Proofs.HighCopyIngressNetRxRouteBulk

namespace Kernel.Proofs.Direct.SlotModel.StackOnly.RxRoute
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

rx_route_rule UserMap.lookup_return
rx_route_rule UserMap.load_pte
rx_route_rule UserMap.lookup_zero
rx_route_rule UserMap.lookup_select
rx_route_rule UserMap.test_pte
rx_route_rule UserMap.Tested.hole
rx_route_rule UserMap.Tested.success
rx_route_rule UserMap.translate_small_tail
rx_route_rule UserMap.translate_small
rx_route_rule UserMap.check_high
rx_route_rule UserMap.calc_index
rx_route_rule UserMap.check_limit
rx_route_rule UserMap.load_pde
rx_route_rule UserMap.HugeEntry.success
rx_route_rule UserMap.HugeEntry.finish
rx_route_rule UserMap.translate_large_tail
rx_route_rule UserMap.translate_leaf
rx_route_rule UserCopy.Bulk.lookup
rx_route_rule UserCopy.Bulk.physical
rx_route_rule UserCopy.Bulk.size
rx_route_rule UserCopy.Bulk.copyCall
rx_route_rule UserCopy.Bulk.advance
rx_route_rule UserCopy.Bulk.translate
rx_route_rule UserCopy.Bulk.prepare
rx_route_rule UserCopy.Bulk.Calling.invoke
rx_route_rule UserCopy.Bulk.cycle
rx_route_rule UserCopy.Bulk.Progress.done
rx_route_rule UserCopy.Bulk.Progress.run
rx_route_rule UserCopy.Bulk.loop

end Kernel.Proofs.Direct.SlotModel.StackOnly.RxRoute
