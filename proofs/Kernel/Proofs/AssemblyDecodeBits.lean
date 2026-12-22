import Kernel.Proofs.AssemblyDecodeRest
import Kernel.Proofs.PrepMsrUserInstrBitBA
import Kernel.Proofs.UserInstrDoubleShift

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

def immediateOrShift (esc : Bool) (v : BitVec 8) : Prop :=
  esc = true ∧ (v = 0xba ∨ v ∈ [0xa4,0xa5,0xac,0xad])

theorem immediateOrShiftProved : UserInstr.Handles immediateOrShift := by
  intro inst s i esc c ip x n j keep op d extra _ _ _ hit
  obtain ⟨rfl,rfl | shift⟩ := hit
  · exact UserInstr.BitForm.opBA op d extra
  exact op.doubleShift d extra shift

def throughBits (esc : Bool) (v : BitVec 8) : Prop :=
  conditionsAndMultiply esc v ∨ immediateOrShift esc v

theorem throughBitsProved : UserInstr.Handles throughBits :=
  conditionsAndMultiplyProved.union immediateOrShiftProved

end Kernel.Proofs.Direct.Assembly.Slice
