import Kernel.Proofs.ColdGuardFillSimdChecks
import Kernel.Proofs.FxStateUserInstrVector
import X86Proofs.Instructions.Xorps.Form

namespace Kernel.Proofs.Direct.UserInstr.Packed
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
open Fx (Action Sets Uniform)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option backward.isDefEq.lazyWhnfCore false

variable {s : BusCpu} {c : Instruction_Context}

theorem Binary.mmFinish_sets (f : Binary) (ip : Addr) (reg : BitVec 3) (a b : BitVec 64) :
    Sets ip (f.mmFinish ip reg a b) := by
  obtain ⟨_,total⟩ := f.mm_ok a b
  unfold Binary.mmFinish
  apply Sets.setTOP
  refine (Sets.next ip).thenUniform (fun _ => ?_)
  refine (Uniform.lift total).bind (fun v => ?_)
  exact (Uniform.writeMMX reg v).bind (fun _ => Uniform.tagZero)

theorem Binary.xxFinish_sets (f : Binary) (legacy : Prefix.Legacy s c)
    (ip : Addr) (reg : BitVec 3) (a b : BitVec 128) :
    Sets ip (f.xxFinish ip c reg a b) := by
  obtain ⟨_,total⟩ := f.xx_ok a b
  unfold Binary.xxFinish
  rw [legacy.1.1.2.2.1,legacy.1.1.2.2.2.1]
  refine (Sets.next ip).thenUniform (fun _ => ?_)
  exact (Uniform.lift total).bind (fun v => Uniform.writeXMM (dest c reg) v)

theorem Binary.mmReg_sets (f : Binary) (ip : Addr) (c : Instruction_Context)
    (reg rm : BitVec 3) : Sets ip (f.mmReg ip c reg rm) := by
  unfold Binary.mmReg
  refine (Uniform.readMMX reg).thenSets (fun _ => ?_)
  refine (Uniform.readMMX rm).thenSets (fun _ => ?_)
  apply mmCheck_sets
  exact f.mmFinish_sets ip reg _ _

theorem Binary.xxReg_sets (f : Binary) (legacy : Prefix.Legacy s c)
    (ip : Addr) (reg rm : BitVec 3) : Sets ip (f.xxReg ip c 3 reg rm) := by
  unfold Binary.xxReg
  refine (Uniform.readXMM (dest c reg) 128 (by decide) (by decide)).thenSets (fun _ => ?_)
  refine (Uniform.lift (calculateRM_run_of_mod3 rm c legacy.1.1.2.2.2.1)).thenSets (fun r => ?_)
  refine (Uniform.readXMM r 128 (by decide) (by decide)).thenSets (fun _ => ?_)
  apply xxCheck_sets
  exact f.xxFinish_sets legacy ip reg _ _

end Kernel.Proofs.Direct.UserInstr.Packed
