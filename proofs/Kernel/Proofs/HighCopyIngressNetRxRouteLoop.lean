import Kernel.Proofs.HighCopyIngressNetRxStamp

namespace Kernel.Proofs.Direct.SlotModel.StackOnly.RxRoute
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

rx_route_rule Start.weaken
rx_route_rule Start.atPc
rx_route_rule Cert.silent
rx_route_rule Cert.push
rx_route_rule Cert.pushX
rx_route_rule Cert.callStep
rx_route_rule Cert.storeImm
rx_route_rule Cert.store32
rx_route_rule Cert.store64
rx_route_rule Cert.atPc
rx_route_rule Cert.iterate
rx_route_rule Cert.jcc
rx_route_rule Cert.jcc32
rx_route_rule Cert.jump
rx_route_rule Cert.call
rx_route_rule Cert.retTo
rx_route_rule Cert.load64Rip
rx_route_rule PrepCopy.Bus.entry
rx_route_rule PrepCopy.Bus.restore
rx_route_rule HighCopy.copy_tail
rx_route_rule HighCopy.copy_restore
rx_route_rule HighCert.Track.weaken
rx_route_rule HighCert.Track.iterate
rx_route_rule HighCert.Track.atPc
rx_route_rule HighCopy.copy_cycle
rx_route_rule HighCopy.memcpy_track
rx_route_rule HighCopy.memcpy_checked
rx_route_rule HighCopy.Rx.limit
rx_route_rule HighCopy.Rx.issueCall
rx_route_rule HighCopy.Rx.repost
rx_route_rule HighCopy.Rx.extend
rx_route_rule HighCert.rxEnter

end Kernel.Proofs.Direct.SlotModel.StackOnly.RxRoute
