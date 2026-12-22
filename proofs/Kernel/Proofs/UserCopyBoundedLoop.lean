import Kernel.Proofs.UserCopyBoundedRule

namespace Kernel.Proofs.Direct.SlotModel.Bounded
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

bounded_copy_rule Cert.atPc using plain
bounded_copy_rule Cert.jcc using plain
bounded_copy_rule Cert.jcc32 using plain
bounded_copy_rule Cert.jump using plain
bounded_copy_rule Cert.call using plain
bounded_copy_rule Cert.retTo using plain
end Kernel.Proofs.Direct.SlotModel.Bounded
