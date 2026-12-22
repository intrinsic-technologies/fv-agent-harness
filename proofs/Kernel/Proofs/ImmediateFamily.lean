import Kernel.Proofs.ImmediateFamilyVerified
import Kernel.Proofs.ImmediateFamilyExtra
import Kernel.Proofs.DirectRegs

namespace Kernel.Proofs.Direct.Form
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem immXor_value {n} (af : Bool) (x y : BitVec n) :
    (xorSpec af x y).1 = x ^^^ y := rfl

macro "imm_family_step " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  reg_step $site with [
    imm81,imm83,immGroup,testF6,testF7,cmp3D,PrepPci.cmpEax,imul69,
    ImmMode.code,ImmMode.width,ImmMode.word,ImmMode.rm,ImmMode.reg,ImmMode.byte,
    byteRegGpr,sub_value,mul_value,UserMap.and_value,immXor_value,$facts,*])

end Kernel.Proofs.Direct.Form
