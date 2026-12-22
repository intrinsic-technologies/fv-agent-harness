import Kernel.Proofs.UserCopyRunBootRule

namespace Kernel.Proofs.Direct.UserCopy.Boot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

usercopy_read Cert.jump
usercopy_read UserCopy.Leaf.finish
usercopy_read UserCopy.Leaf.probe
usercopy_read UserCopy.Leaf.advance
usercopy_read UserCopy.Leaf.scan
usercopy_read UserCopy.Leaf.prepare
usercopy_read UserCopy.Leaf.align
usercopy_read UserCopy.Leaf.check_table
usercopy_read UserCopy.Leaf.check_upper
usercopy_read UserCopy.Leaf.check_large
usercopy_read UserCopy.Leaf.check_high
usercopy_read UserCopy.Bulk.header
usercopy_read UserCopy.Bulk.checkResult
usercopy_read UserCopy.Bulk.test
usercopy_read UserCopy.Bulk.physical
usercopy_read UserCopy.Bulk.size
usercopy_read UserCopy.Bulk.advance

end Kernel.Proofs.Direct.UserCopy.Boot
