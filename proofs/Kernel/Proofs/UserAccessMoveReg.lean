import Kernel.Proofs.UserAccessMoveWrite

namespace Kernel.Proofs.Direct.UserAccess
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open UserInstr.Prefix (SM Variant)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false
set_option pp.maxSteps 350

variable {i : Fin 16} {s : BusCpu} {w : Int}

theorem StackRun.move (width : MoveWidth w) (x : Runtime.Bits w) (k : Runtime.Bits w → SM Unit)
    (tail : StackRun i s (k x)) :
    StackRun i s (liftM (Instructions.Operations.MOV w x) >>= k) := by
  refine step _ _ x ?_ tail
  rcases width with rfl | rfl | rfl | rfl <;> intro z <;> rfl

theorem StackRun.exchange (width : MoveWidth w) (x y : Runtime.Bits w)
    (k : Runtime.Bits w × Runtime.Bits w → SM Unit) (tail : StackRun i s (k (y,x))) :
    StackRun i s (liftM (Instructions.Operations.XCHG w x y) >>= k) := by
  refine step _ _ (y,x) ?_ tail
  rcases width with rfl | rfl | rfl | rfl <;> intro z <;> rfl

variable [inst : Bindings] {n : Nat} {c : Instruction_Context} {ip : Addr}

theorem moveAccess (d : UserInstr.DecoderState inst i s) : AccessState inst i s :=
  ⟨d.hardware,d.memory.holes,d.memory.slots i⟩

namespace MoveStep

theorem reg88 (d : UserInstr.DecoderState inst i s)
    (can : UserInstr.Canonical ip) (reg rm : BitVec 3) :
    MoveStep i s n (Instructions.MOV_GPR8_GPR8_88 ip c reg rm) := by
  unfold Instructions.MOV_GPR8_GPR8_88
  refine byte d.mode _ _ _ ?_
  intro x
  refine guard (c.lock_prefix_present = true) _ ?_
  refine next ip _ can ?_
  refine StackRun.move (.inl rfl) x _ ?_
  exact GprOnly.stack (((moveAccess d).after n).next ip) (.byte _ _ _)

theorem reg89 (d : UserInstr.DecoderState inst i s) (legacy : UserInstr.Prefix.Legacy s c)
    (can : UserInstr.Canonical ip) (reg rm : BitVec 3) :
    MoveStep i s n (Instructions.MOV_GPRv_GPRv_89 ip c reg rm) := by
  unfold Instructions.MOV_GPRv_GPRv_89
  refine wide d.mode _ (.inr legacy.operand) _ ?_
  intro x
  refine guard (c.lock_prefix_present = true) _ ?_
  refine next ip _ can ?_
  refine StackRun.move (.inr legacy.operand) x _ ?_
  exact GprOnly.stack (((moveAccess d).after n).next ip) (.wide _ (.inr legacy.operand) _)

theorem reg8A (d : UserInstr.DecoderState inst i s)
    (can : UserInstr.Canonical ip) (reg rm : BitVec 3) :
    MoveStep i s n (Instructions.MOV_GPR8_GPR8_8A ip c reg rm) := by
  unfold Instructions.MOV_GPR8_GPR8_8A
  refine byte d.mode _ _ _ ?_
  intro x
  refine guard (c.lock_prefix_present = true) _ ?_
  refine next ip _ can ?_
  refine StackRun.move (.inl rfl) x _ ?_
  exact GprOnly.stack (((moveAccess d).after n).next ip) (.byte _ _ _)

theorem reg8B (d : UserInstr.DecoderState inst i s) (legacy : UserInstr.Prefix.Legacy s c)
    (can : UserInstr.Canonical ip) (reg rm : BitVec 3) :
    MoveStep i s n (Instructions.MOV_GPRv_GPRv_8B ip c reg rm) := by
  unfold Instructions.MOV_GPRv_GPRv_8B
  refine wide d.mode _ (.inr legacy.operand) _ ?_
  intro x
  refine guard (c.lock_prefix_present = true) _ ?_
  refine next ip _ can ?_
  refine StackRun.move (.inr legacy.operand) x _ ?_
  exact GprOnly.stack (((moveAccess d).after n).next ip) (.wide _ (.inr legacy.operand) _)

theorem reg86 (d : UserInstr.DecoderState inst i s)
    (can : UserInstr.Canonical ip) (reg rm : BitVec 3) :
    MoveStep i s n (Instructions.XCHG_GPR8_GPR8 ip c reg rm) := by
  unfold Instructions.XCHG_GPR8_GPR8
  refine byte d.mode _ _ _ ?_
  intro x
  refine byte d.mode _ _ _ ?_
  intro y
  refine guard (c.lock_prefix_present = true) _ ?_
  refine next ip _ can ?_
  refine StackRun.exchange (.inl rfl) x y _ ?_
  exact GprOnly.stack (((moveAccess d).after n).next ip) (.seq _ _ (.byte _ _ _) (.byte _ _ _))

theorem reg87 (d : UserInstr.DecoderState inst i s) (legacy : UserInstr.Prefix.Legacy s c)
    (can : UserInstr.Canonical ip) (reg rm : BitVec 3) :
    MoveStep i s n (Instructions.XCHG_GPRv_GPRv ip c reg rm) := by
  unfold Instructions.XCHG_GPRv_GPRv
  refine wide d.mode _ (.inr legacy.operand) _ ?_
  intro x
  refine wide d.mode _ (.inr legacy.operand) _ ?_
  intro y
  refine guard (c.lock_prefix_present = true) _ ?_
  refine next ip _ can ?_
  refine StackRun.exchange (.inr legacy.operand) x y _ ?_
  exact GprOnly.stack (((moveAccess d).after n).next ip) (.seq _ _ (.wide _ (.inr legacy.operand) _) (.wide _ (.inr legacy.operand) _))

end MoveStep
end Kernel.Proofs.Direct.UserAccess
