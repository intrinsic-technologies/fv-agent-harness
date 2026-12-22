import Kernel.Proofs.UserAccessMoveLoad
import Kernel.Proofs.UserInstrModRM
import X86Proofs.Step.Decode.Legacy0
import X86Proofs.Step.Escape

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec UserAccess
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false
set_option pp.maxSteps 350

variable [inst : Bindings] {s : BusCpu} {i : Fin 16} {ip : Addr} {c : Instruction_Context}
  {x b : BitVec 8} {n j : Nat} {keep esc : Bool}

def MoveSelection (i : Fin 16) (s : BusCpu) (ip : Addr) (body : Prefix.SM Unit)
    (b : BitVec 8) : Prop :=
  ∃ a : Prefix.SM Unit, ((∀ k, MoveStep i s k a) ∨
    a = Unimplemented_Feature "unselected instruction form" false true) ∧
    ∀ z t : BusCpu, (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.ok b,t) →
      In64BitMode t → DecoderFeatures t → body.run z = a.run t

theorem MoveSelection.invalid {body : Prefix.SM Unit}
    (run : ∀ z t : BusCpu, (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.ok b,t) →
      In64BitMode t → DecoderFeatures t → body.run z = (.error Prefix.ud,t)) :
    MoveSelection i s ip body b :=
  ⟨liftM Report_Invalid_Opcode,.inl (fun k => .inl (.inl ⟨_,k,.inr rfl,fun _ _ => rfl⟩)),run⟩

theorem Opcode.moveRM (op : Opcode i s esc c ip x n j keep) (d : DecoderState inst i s)
    (body : Prefix.SM Unit) (dispatch : op.RunsForm j body)
    (fail : ∀ (z t : BusCpu) (e : Prefix.Error),
      (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.error e,t) → body.run z = (.error e,t))
    (cases : ∀ b, MoveSelection i s ip body b) : PathReplay i s := by
  rcases op.modRM d body dispatch fail (fun b => (cases b).choose)
      (fun z t b => (cases b).choose_spec.2 z t) with done | ⟨b,k,form⟩
  · exact done
  · rcases (cases b).choose_spec.1 with step | gap
    · exact op.moveStep d (step k) form
    · rw [gap] at form
      exact op.unselected k form

end Kernel.Proofs.Direct.UserInstr
