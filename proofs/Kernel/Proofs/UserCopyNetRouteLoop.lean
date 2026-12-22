import Kernel.Proofs.UserCopyNetStamp

namespace Kernel.Proofs.Direct.SlotModel.StackOnly.CopyRoute
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

network_copy_rule Start.weaken
network_copy_rule Start.atPc
network_copy_rule Cert.silent
network_copy_rule Cert.push
network_copy_rule Cert.pushX
network_copy_rule Cert.callStep
network_copy_rule Cert.storeImm
network_copy_rule Cert.store32
network_copy_rule Cert.store64
network_copy_rule Cert.atPc
network_copy_rule Cert.iterate
network_copy_rule Cert.jcc
network_copy_rule Cert.jcc32
network_copy_rule Cert.jump
network_copy_rule Cert.call
network_copy_rule Cert.retTo
network_copy_rule Cert.load64Rip
network_copy_rule PrepCopy.Bus.entry
network_copy_rule PrepCopy.Bus.restore
network_copy_rule HighCopy.copy_tail
network_copy_rule HighCopy.copy_restore
network_copy_rule HighCert.Track.weaken
network_copy_rule HighCert.Track.iterate
network_copy_rule HighCert.Track.atPc
network_copy_rule HighCopy.copy_cycle
network_copy_rule HighCopy.memcpy_track
network_copy_rule HighCopy.memcpy_checked
network_copy_rule HighCopy.Rx.limit
network_copy_rule HighCopy.Rx.issueCall
network_copy_rule HighCopy.Rx.repost
network_copy_rule HighCopy.Rx.extend
network_copy_rule HighCert.rxEnter

end Kernel.Proofs.Direct.SlotModel.StackOnly.CopyRoute
