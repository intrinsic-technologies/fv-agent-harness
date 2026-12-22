import Kernel.Proofs.ServiceOpen

namespace Kernel.Proofs.Direct.NicBar
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false

structure AdminRegs (cfg : Ena.Config) (m : Ram) : Prop where
  aq : regWord cfg m Reg.aqBase 8 = 0x1601000
  acq : regWord cfg m Reg.acqBase 8 = 0x1602000
  aqCaps : regWord cfg m Reg.aqCaps 4 = 0x400020
  acqCaps : regWord cfg m Reg.acqCaps 4 = 0x400020
  mask : regWord cfg m Reg.intrMask 4 = 1

end Kernel.Proofs.Direct.NicBar
