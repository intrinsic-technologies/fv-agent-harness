import Kernel.Proofs.ProcRecoveryIdent
import Kernel.Proofs.RegistryPCLoaderRule
import Kernel.Proofs.RegistryPCReturn

namespace Kernel.Proofs.Registry.PC
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.ElfLoader Direct Direct.ProcRecovery.Magic
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

registry_load Cert.jcc32

def IdentAt (x : View) (pc : Addr) (y : View) :=
  y.pc = pc ∧ y.regs = x.regs ∧ y.ram = x.ram

end Kernel.Proofs.Registry.PC
