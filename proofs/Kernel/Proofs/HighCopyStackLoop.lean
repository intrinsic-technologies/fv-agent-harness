import Kernel.Proofs.HighCopyStackRule

namespace Kernel.Proofs.Direct.SlotModel.StackOnly
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

highcopy_stack_rule Cert.atPc
highcopy_stack_rule Cert.iterate
highcopy_stack_rule Cert.jcc
highcopy_stack_rule Cert.jcc32
highcopy_stack_rule Cert.jump
highcopy_stack_rule Cert.call
highcopy_stack_rule Cert.retTo
highcopy_stack_rule Cert.load64Rip
highcopy_stack_rule PrepCopy.Bus.entry
highcopy_stack_rule PrepCopy.Bus.restore
highcopy_stack_rule HighCopy.copy_tail
highcopy_stack_rule HighCopy.copy_restore
end Kernel.Proofs.Direct.SlotModel.StackOnly
