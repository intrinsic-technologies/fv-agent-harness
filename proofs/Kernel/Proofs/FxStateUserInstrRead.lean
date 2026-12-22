import Kernel.Proofs.FxStateUserInstrAddress
import Kernel.Proofs.UserInstrMemory
import Kernel.Proofs.UserAccessChain

namespace Kernel.Proofs.Direct.UserInstr.Fx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {esc keep : Bool} {c : Instruction_Context}
  {ip : Addr} {x : BitVec 8} {n j k N : Nat}

theorem Selected.read {op : Opcode i s esc c ip x n j keep}
    {seg : Segment} {off a next : Addr} {align : Memory_Alignment_Type}
    {body : BitVec N → Action Unit}
    (sel : Selected op k (Logical_Mem_Read seg off N .Memory_Read align false >>= body))
    (d : DecoderState inst i s) (hs : UserAccess.SegmentOK seg off a)
    (w : UserAccess.Width N) (pc : Canonical next) (post : ∀ v, Sets next (body v)) :
    PathReplay i s := by
  have acc : UserAccess.AccessState inst i s := ⟨d.hardware,d.memory.holes,d.memory.slots i⟩
  have h := acc.after k
  rcases UserAccess.read h.hardware h.holes h.backed hs w align .Memory_Read (.inl rfl)
      false (by intro bad; contradiction) (by intro bad; contradiction) with
      ⟨err,fault,run⟩ | ⟨v,run⟩
  · let t := afterFetches (afterFetches s k) 1
    refine (op.memoryFault d (Regs.linear s s.Next_IP s.RFLAGS) (.refl _) (noData t)
      (noData_confined i t) fault ?_).path
    intro z vz
    rw [sel z vz]
    refine congrArg some ((specM_bind_run_error _ _ (run _ (UserAccess.variantAfter vz k))).trans ?_)
    obtain ⟨_,_,_,_,rfl⟩ := vz
    rfl
  · let t := dataAccess (afterFetches s k) "load"
    refine (post v).afterRead op d t ⟨t.oracle,["load"],[]⟩ (.refl _) id
      (noData_confined i t) pc ?_
    intro z vz
    rw [sel z vz]
    refine congrArg some ((specM_bind_run _ _ (run _ (UserAccess.variantAfter vz k))).trans ?_)
    obtain ⟨_,_,_,_,rfl⟩ := vz
    rfl

end Kernel.Proofs.Direct.UserInstr.Fx
