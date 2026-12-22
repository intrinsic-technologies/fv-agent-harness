import Kernel.Proofs.SlotModelForms
import Kernel.Proofs.Loop
import Kernel.Proofs.Guard

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

slot_rule Cert.iterate
slot_rule Cert.atPc
slot_rule Cert.jcc
slot_rule Cert.jcc32
slot_rule Cert.jump
slot_rule Cert.call
slot_rule Cert.storeRip
slot_rule Cert.store64Rip
slot_rule Cert.load64Rip
slot_rule Cert.retTo

macro "slot_step " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine Cert.issue $site ?_ ?_ (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [$facts,*]; done)
   all_goals try direct_regs [Form.push,Form.pushX,Form.storeImm,Form.call,
     Form.store8X,Form.store8,Form.store32,Form.store64,Form.storeImm8,Form.storeImm32,
     Form.store32X,Form.orMem64,Direct.Form.cmpMem8,
     Direct.Form.imm32X,Direct.Form.subImm8,Direct.Form.mulImm32,Direct.Form.shiftCL,
     Direct.Form.sub_value,Direct.Form.mul_value,Direct.Form.jcc32,
     Direct.Form.jump,Direct.Form.jmp8,Direct.Form.jmp32,
     Direct.Form.move,Direct.Form.imm32,Direct.Form.xor32,Direct.Form.nop,
     Direct.Form.load32,Direct.Form.add8,Direct.Form.compare8,Direct.Form.jcc,
     Direct.Form.pop,Direct.Form.ret,Direct.Form.load64,Direct.Form.shl64,
     Direct.Form.or64,Direct.Form.read8,Direct.Form.rom8,Direct.Form.nop2,Direct.Form.cmp64,
     shortReg,nopMemLen,$facts,*]))

macro "slot_guard " "[" args:term,* "]" : tactic => `(tactic|
  (try simp only [$[$args:term],*]
   first
    | with_reducible assumption
    | (unfold Workspace; direct_bounds)
    | direct_bounds
    | assumption
    | (apply And.intro
       · first | (unfold Workspace; direct_bounds) | direct_bounds
       · first | (apply Inside.returnPc; · assumption
                  decide)
               | decide)))

end Kernel.Proofs.Direct.SlotModel
