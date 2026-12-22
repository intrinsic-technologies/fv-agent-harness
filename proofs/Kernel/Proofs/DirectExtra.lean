import Kernel.Proofs.RegisterExtra
import Kernel.Proofs.BranchJump
import Kernel.Proofs.StoreRex
import Kernel.Proofs.StoreSmall
import Kernel.Proofs.MemoryExtra

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

macro "extra_step " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (reg_step $site with [Form.subImm8,Form.imm32X,Form.mulImm32,Form.shiftCL,
    Form.storeImm8,Form.storeImm32,Form.store32X,Form.cmpMem8,Form.orMem64,
    Form.mul_value,Form.sub_value,$facts,*]))

end Kernel.Proofs.Direct
