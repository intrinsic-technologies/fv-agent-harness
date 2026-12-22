import Kernel.Proofs.LocalForms

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

@[simp] theorem index_val (r : BitVec 5) : (gprIndex r).val = r.toNat := rfl

macro "direct_normalize" : tactic => `(tactic|
  simp [Form.push, Form.move, Form.imm32, Form.call, Form.xor32, Form.nop,
    Form.load32, Form.store32, Form.add8, Form.compare8, Form.jcc, Form.storeImm,
    Form.pop, Form.ret, noGuard, Effect.apply, Write.ram,
    View.sp, View.put, View.ea, View.reg, shortReg, rmReg, srcReg, gprNumber,
    opcodeReg, modrmRm, modrmReg, rexB, rexR, AddrMode.tail, Disp.value, Disp.bytes,
    nopMemLen, immBytes_length, Vector.getElem_set, Form.overwrite])

macro "direct_step " site:term : tactic => `(tactic|
  (refine Cert.issue $site ?_ ?_ (fun _ => ?_)
   case refine_1 => first | rfl | (direct_normalize; done)
   all_goals try direct_normalize))
end Kernel.Proofs.Direct
