import Kernel.Proofs.MemCmpFamilyWide

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs

macro "memcmp_family_normalize " "[" facts:term,* "]" : tactic => `(tactic|
  direct_regs [
    Form.memCmp,Form.memCmpByte,Form.memCmpRegByte,Form.memCmpImm32Rex,
    Form.cmpMem8Imm8,Form.cmpMem8Imm8X,Form.cmpRegMem8,Form.cmpRegMem8X,
    Form.cmpMem16Reg,Form.cmpRegMem16,Form.cmpMem16Imm8,Form.cmpMem16Imm8X,
    WordCompare.memReg,WordCompare.regMem,WordCompare.imm8,WordCompare.imm8X,
    WordCompare.Op.form,WordCompare.Op.memReg,WordCompare.Op.regMem,
    WordCompare.Op.imm8,WordCompare.Op.imm8X,Form.cmpMem32Imm8,ProcessRun.cmpDword,
    Form.cmpMem32Reg,UserMap.cmpMem32Reg,Form.cmpMem32Imm8X,Form.cmpMem32RegX,
    Form.cmpRegMem32,Form.cmpRegMem32X,Form.cmpMem32Imm32,Form.cmpMem32Imm32X,
    DwordCompare.loadFlags,DwordCompare.imm8X,DwordCompare.imm32,
    DwordCompare.regMem,DwordCompare.regMemX,DwordCompare.memRegX,
    Form.cmpMem64Reg,Form.cmpRegMem64,Form.cmpMem64Imm32,Form.cmpMem8,
    PrepMap.Compare.regMem64,PrepMap.Compare.memReg64,$facts,*])

macro "memcmp_family_step " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine Cert.issue $site ?_ ?_ (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [$facts,*]; done)
   case' refine_3 => memcmp_family_normalize [$facts,*]
   case' refine_2 => memcmp_family_normalize []))

end Kernel.Proofs.Direct
