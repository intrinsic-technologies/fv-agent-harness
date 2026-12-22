import Kernel.Proofs.ColdGuardFillSimdBinary
import Kernel.Proofs.ColdGuardFillSimdTags

namespace Kernel.Proofs.Direct.UserInstr.Packed
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
open Fx (Action Sets Uniform)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 250000
set_option backward.isDefEq.lazyWhnfCore false

variable {ip : Addr} {m : Action Unit}

theorem reject (p : Bool) (h : Sets ip m) :
    Sets ip (do
      if p then liftM Report_Invalid_Opcode
      m) := by
  cases p
  · exact h
  · exact Sets.invalid ip

theorem unavailable (p : Bool) (h : Sets ip m) :
    Sets ip (do
      if p then liftM Report_Not_Available_Exception
      m) := by
  cases p
  · exact h
  · exact Sets.unavailable ip

theorem cr0 (h : Sets ip m) :
    Sets ip (do
      if (← CR0.EM) == 0b1 then liftM Report_Invalid_Opcode
      if (← CR0.TS) == 0b1 then liftM Report_Not_Available_Exception
      m) := by
  have em : Uniform CR0.EM :=
    Uniform.read (v := fun s => Runtime.BitSlice.get s.CR0 2 1) (fun _ => rfl) (fun _ _ => rfl)
  have ts : Uniform CR0.TS :=
    Uniform.read (v := fun s => Runtime.BitSlice.get s.CR0 3 1) (fun _ => rfl) (fun _ _ => rfl)
  refine em.thenSets (fun _ => ?_)
  apply reject
  refine ts.thenSets (fun _ => ?_)
  exact unavailable _ h

theorem cr4 (h : Sets ip m) :
    Sets ip (do
      if (← CR4.OSFXSR) == 0b0 then liftM Report_Invalid_Opcode
      m) := by
  have enabled : Uniform CR4.OSFXSR :=
    Uniform.read (v := fun s => Runtime.BitSlice.get s.CR4 9 1) (fun _ => rfl) (fun _ _ => rfl)
  refine enabled.thenSets (fun _ => ?_)
  exact reject _ h

theorem mmCheck_sets (c : Instruction_Context) (h : Sets ip m) : Sets ip (mmCheck c m) := by
  unfold mmCheck
  iterate 4 apply reject
  apply cr0
  exact Uniform.checkPending.thenSets (fun _ => h)

theorem xxCheck_sets (c : Instruction_Context) (h : Sets ip m) : Sets ip (xxCheck c m) := by
  unfold xxCheck
  iterate 3 apply reject
  apply cr4
  exact cr0 h

end Kernel.Proofs.Direct.UserInstr.Packed
