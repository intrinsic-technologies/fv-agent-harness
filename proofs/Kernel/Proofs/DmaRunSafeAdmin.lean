import Kernel.Proofs.ServiceOpen

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open scoped Service
openEnaInternals
set_option autoImplicit false

structure SafeCommand (cmd : ByteArray) : Prop where
  host : field cmd 2 1 = 9 → field cmd 17 1 = 28 → field cmd 20 8 = 0x1608000
  rss : field cmd 2 1 = 9 → field cmd 17 1 = 12 → field cmd 8 8 = 0x1609000

def SafeAdmin (d : Device) (m : Ram) : Prop :=
  ∀ tail, d.ctrl.adminTail = some tail →
    advance d.adminHead tail 32 = some 1 ∧
    ∃ cmd, readBytes m (ringEntry enaAqBase 32 64 d.adminHead) 64 = some cmd ∧ SafeCommand cmd

end Kernel.Proofs.Direct.DmaRun
