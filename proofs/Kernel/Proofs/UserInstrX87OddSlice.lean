import Kernel.Proofs.UserInstrX87OddPartial

namespace Kernel.Proofs.Direct.UserInstr.X87Odd
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

theorem mask_exp : Runtime.assignSlice (0 : BitVec 80) 64 15 (0 : Runtime.Bits 15) = 0 := by
  decide

theorem mask_sign : Runtime.assignSlice (0 : BitVec 80) 79 1 (0 : Runtime.Bits 1) = 0 := by
  decide

theorem writeExp_ofValue (p : F80_Type) (v : Runtime.Bits 15) :
    (Runtime.InitializedBits.ofValue p).writeSlice 64 15 v =
      Runtime.InitializedBits.ofValue (Runtime.assignSlice p 64 15 v) := by
  simp only [Runtime.InitializedBits.writeSlice,Runtime.InitializedBits.ofValue,mask_exp]

theorem writeSign_ofValue (p : F80_Type) (v : Runtime.Bits 1) :
    (Runtime.InitializedBits.ofValue p).writeSlice 79 1 v =
      Runtime.InitializedBits.ofValue (Runtime.assignSlice p 79 1 v) := by
  simp only [Runtime.InitializedBits.writeSlice,Runtime.InitializedBits.ofValue,mask_sign]

theorem setExpPartial_eq (b : Runtime.InitializedBits 80) (v : Runtime.Bits 15) :
    (F80_Type.setExponent.partial b v : PAction _) =
      Pure.pure (b.writeSlice 64 15 (BitVec.extractLsb' 0 15 v)) := rfl

theorem setSignPartial_eq (b : Runtime.InitializedBits 80) (v : Runtime.Bit) :
    (F80_Type.setSign.partial b v : PAction _) =
      Pure.pure (b.writeSlice 79 1 (BitVec.extractLsb' 0 1 v)) := rfl

theorem expPartial_ofValue (p : F80_Type) :
    (F80_Type.Exponent.partial (Runtime.InitializedBits.ofValue p) : PAction _) =
      Pure.pure (Runtime.BitSlice.get p 64 15) := by
  simp only [F80_Type.Exponent.partial,Runtime.InitializedBits.readSlice,
    Runtime.InitializedBits.ofValue]
  refine ite_eq_left_of_eq_true _ _ (eq_true ?_)
  decide +kernel

end Kernel.Proofs.Direct.UserInstr.X87Odd
