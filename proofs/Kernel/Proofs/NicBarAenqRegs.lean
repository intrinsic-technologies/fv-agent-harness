import Kernel.Proofs.ServiceOpen

namespace Kernel.Proofs.Direct.NicBar
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false

structure AenqRegs (cfg : Ena.Config) (m : Ram) : Prop where
  base : regWord cfg m Reg.aenqBase 8 = cfg.dmaBase + 0x7000
  caps : regWord cfg m Reg.aenqCaps 4 = 0x400010

end Kernel.Proofs.Direct.NicBar
