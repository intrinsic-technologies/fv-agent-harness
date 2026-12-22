import Kernel.Proofs.UserAccessMoveReg
import X86Proofs.Instructions.Movsx.Operation
import X86Proofs.Instructions.Movzx.Operation

namespace Kernel.Proofs.Direct.UserAccess
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open UserInstr.Prefix (SM Variant)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false
set_option pp.maxSteps 350

variable {i : Fin 16} {s : BusCpu} {w m : Int}

theorem StackRun.sign (width : w = 16 ∨ w = 32 ∨ w = 64) (src : m = 8 ∨ m = 16 ∨ m = 32)
    (le : m ≤ w) (x : Runtime.Bits m) (k : Runtime.Bits w → SM Unit)
    (tail : ∀ v, StackRun i s (k v)) :
    StackRun i s (liftM (Instructions.Operations.MOVSX w m x) >>= k) := by
  obtain ⟨b,_,rfl⟩ := MoveWidth.nat (w := w) (.inr width)
  obtain ⟨a,_,rfl⟩ := MoveWidth.nat (w := m) (by unfold MoveWidth; omega)
  exact step _ _ (movsxSpec b x)
    (fun z => movsx_operation z a b (by omega) (by omega) (by omega) x) (tail _)

theorem StackRun.zero (width : w = 16 ∨ w = 32 ∨ w = 64) (src : m = 8 ∨ m = 16)
    (x : Runtime.Bits m) (k : Runtime.Bits w → SM Unit)
    (tail : ∀ v, StackRun i s (k v)) :
    StackRun i s (liftM (Instructions.Operations.MOVZX m w x) >>= k) := by
  obtain ⟨b,_,rfl⟩ := MoveWidth.nat (w := w) (.inr width)
  obtain ⟨a,_,rfl⟩ := MoveWidth.nat (w := m) (by unfold MoveWidth; omega)
  exact step _ _ (movzxSpec b x)
    (fun z => movzx_operation_of_sizes z a b (by omega) (by omega) x) (tail _)

theorem minOperand (width : w = 16 ∨ w = 32 ∨ w = 64) :
    (Std.Integer.Min w 32 = 16 ∨ Std.Integer.Min w 32 = 32) ∧ Std.Integer.Min w 32 ≤ w := by
  rcases width with rfl | rfl | rfl <;> decide

namespace MoveStep
variable [inst : Bindings] {n : Nat} {c : Instruction_Context} {ip : Addr}

theorem regB6 (d : UserInstr.DecoderState inst i s) (legacy : UserInstr.Prefix.Legacy s c)
    (can : UserInstr.Canonical ip) (reg rm : BitVec 3) :
    MoveStep i s n (Instructions.MOVZX_GPRv_GPR8 ip c reg rm) := by
  have w := legacy.operand
  unfold Instructions.MOVZX_GPRv_GPR8
  refine byte d.mode _ _ _ ?_
  intro x
  refine guard (c.lock_prefix_present = true) _ ?_
  refine next ip _ can ?_
  refine StackRun.zero w (m := 8) (by decide) x _ ?_
  intro v
  exact GprOnly.stack (((moveAccess d).after n).next ip) (.wide _ (.inr w) v)

theorem regB7 (d : UserInstr.DecoderState inst i s) (legacy : UserInstr.Prefix.Legacy s c)
    (can : UserInstr.Canonical ip) (reg rm : BitVec 3) :
    MoveStep i s n (Instructions.MOVZX_GPRv_GPR16 ip c reg rm) := by
  have w := legacy.operand
  unfold Instructions.MOVZX_GPRv_GPR16
  refine wide d.mode _ (w := 16) (.inr (.inl rfl)) _ ?_
  intro x
  refine guard (c.lock_prefix_present = true) _ ?_
  refine next ip _ can ?_
  refine StackRun.zero w (m := 16) (by decide) x _ ?_
  intro v
  exact GprOnly.stack (((moveAccess d).after n).next ip) (.wide _ (.inr w) v)

theorem regBE (d : UserInstr.DecoderState inst i s) (legacy : UserInstr.Prefix.Legacy s c)
    (can : UserInstr.Canonical ip) (reg rm : BitVec 3) :
    MoveStep i s n (Instructions.MOVSX_GPRv_GPR8 ip c reg rm) := by
  have w := legacy.operand
  unfold Instructions.MOVSX_GPRv_GPR8
  refine byte d.mode _ _ _ ?_
  intro x
  refine guard (c.lock_prefix_present = true) _ ?_
  refine next ip _ can ?_
  refine StackRun.sign w (m := 8) (by decide) (by omega) x _ ?_
  intro v
  exact GprOnly.stack (((moveAccess d).after n).next ip) (.wide _ (.inr w) v)

theorem regBF (d : UserInstr.DecoderState inst i s) (legacy : UserInstr.Prefix.Legacy s c)
    (can : UserInstr.Canonical ip) (reg rm : BitVec 3) :
    MoveStep i s n (Instructions.MOVSX_GPRv_GPR16 ip c reg rm) := by
  have w := legacy.operand
  unfold Instructions.MOVSX_GPRv_GPR16
  refine wide d.mode _ (w := 16) (.inr (.inl rfl)) _ ?_
  intro x
  refine guard (c.lock_prefix_present = true) _ ?_
  refine next ip _ can ?_
  refine StackRun.sign w (m := 16) (by decide) (by omega) x _ ?_
  intro v
  exact GprOnly.stack (((moveAccess d).after n).next ip) (.wide _ (.inr w) v)

theorem reg63 (d : UserInstr.DecoderState inst i s) (legacy : UserInstr.Prefix.Legacy s c)
    (can : UserInstr.Canonical ip) (reg rm : BitVec 3) :
    MoveStep i s n (Instructions.MOVSXD_GPRv_GPRz ip c reg rm) := by
  have w := legacy.operand
  unfold Instructions.MOVSXD_GPRv_GPRz
  obtain ⟨sz,le⟩ := minOperand w
  refine wide d.mode _ (w := Std.Integer.Min c.operand_size 32) (by unfold MoveWidth; omega) _ ?_
  intro x
  refine guard (c.lock_prefix_present = true) _ ?_
  refine next ip _ can ?_
  refine StackRun.sign w (.inr sz) le x _ ?_
  intro v
  exact GprOnly.stack (((moveAccess d).after n).next ip) (.wide _ (.inr w) v)

end MoveStep
end Kernel.Proofs.Direct.UserAccess
