import Kernel.Proofs.UserAccessMoveSelect

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec UserAccess
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false
set_option pp.maxSteps 350

variable {s : BusCpu} {i : Fin 16} {ip : Addr} {c : Instruction_Context}
  {x b : BitVec 8} {n j : Nat} {keep esc : Bool}

def MoveStop (act : Prefix.SM Unit) : Prop :=
  (∀ t, In64BitMode t → act.run t = (.error Prefix.ud,t)) ∨
  (∀ t, In64BitMode t → act.run t =
    (Unimplemented_Feature "unselected instruction form" false true).run t)

theorem MoveStop.mode (k : Bool → Prefix.SM Unit) (rest : MoveStop (k true)) :
    MoveStop (In_64Bit_Mode >>= k) := by
  rcases rest with bad|gap
  · exact .inl (fun t h => (specM_bind_run _ k h).trans (bad t h))
  · exact .inr (fun t h => (specM_bind_run _ k h).trans (gap t h))

theorem MoveStop.guard (p : Bool) (k : Unit → Prefix.SM Unit) (rest : MoveStop (k ())) :
    MoveStop (if p then liftM Report_Invalid_Opcode >>= k else k ()) := by
  cases p
  · exact rest
  · exact .inl (fun _ _ => rfl)

theorem MoveStop.last :
    MoveStop (Unimplemented_Feature "unselected instruction form" false true) :=
  .inr (fun _ _ => rfl)

theorem MoveSelection.stop [inst : Bindings] {body act : Prefix.SM Unit} (stop : MoveStop act)
    (run : ∀ z t : BusCpu, (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.ok b,t) →
      In64BitMode t → DecoderFeatures t → body.run z = act.run t) :
    MoveSelection i s ip body b := by
  rcases stop with bad|gap
  · exact .invalid (fun z t rd m f => (run z t rd m f).trans (bad t m))
  · exact ⟨_,.inr rfl,fun z t rd m f => (run z t rd m f).trans (gap t m)⟩

end Kernel.Proofs.Direct.UserInstr
