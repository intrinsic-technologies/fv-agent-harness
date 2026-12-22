import Kernel.Proofs.FxStateUserInstrForm

namespace Kernel.Proofs.Direct.UserInstr.Fx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 200000

theorem Uniform.setTOP (v : BitVec 3) : Uniform (FP87_Status.setTOP v) := by
  unfold FP87_Status.setTOP
  exact Uniform.modify _ (fun _ => ⟨rfl,rfl,.refl _,id⟩) (fun _ _ => rfl)

theorem Sets.setTOP {ip : Addr} {m : Action Unit} (h : Sets ip m) :
    Sets ip (do
      FP87_Status.setTOP 0
      m) :=
  (Uniform.setTOP 0).thenSets (fun _ => h)

theorem Uniform.tag (v : BitVec 16) : Uniform (FP87_Tag_Word.assign v) := by
  unfold FP87_Tag_Word.assign
  exact Uniform.modify _ (fun _ => ⟨rfl,rfl,.refl _,id⟩) (fun _ _ => rfl)

theorem Uniform.tagZero : Uniform (do
    FP87_Tag_Word.assign (← Std.Bits.Zero 16)) := by
  refine Uniform.bind ?_ (fun v => Uniform.tag v)
  exact Uniform.value (v := (0 : BitVec 16)) (fun _ => rfl)

end Kernel.Proofs.Direct.UserInstr.Fx
