import Kernel.Proofs.UserAccessStackDecode
import Kernel.Proofs.UserInstrAddress
import Kernel.Proofs.UserInstrBswap

namespace Kernel.Proofs.Direct.UserAccess
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open UserInstr (Canonical)
open UserInstr.Prefix (SM Variant)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false
set_option pp.maxSteps 350

def MoveStep (i : Fin 16) (s : BusCpu) (n : Nat) (act : SM Unit) : Prop :=
  StackStep i s n act ∨
  ∃ e j, DataFault e ∧ ∀ z, Variant i s z →
    act.run (afterFetches z n) = (.error e,afterFetches (afterFetches z j) 1)

namespace MoveStep
variable {i : Fin 16} {s : BusCpu} {n j : Nat} {act other : SM Unit} {α : Type}
  {ip : Addr} {c : Instruction_Context} {seg : Segment} {off a : Addr}

theorem lift (ok : MoveStep i s j other)
    (eq : ∀ z, Variant i s z →
      act.run (afterFetches z n) = other.run (afterFetches z j)) : MoveStep i s n act := by
  rcases ok with step | ⟨e,l,err,fail⟩
  · exact .inl (step.lift eq)
  · exact .inr ⟨e,l,err,fun z v => (eq z v).trans (fail z v)⟩

theorem step (b : SM α) (k : α → SM Unit) (x : α)
    (ok : ∀ z, b.run z = (.ok x,z)) (rest : MoveStep i s n (k x)) :
    MoveStep i s n (b >>= k) :=
  rest.lift (fun _ _ => specM_bind_run _ _ (ok _))

theorem bind (b : SM α) (k : α → SM Unit) {P : α → Prop}
    (read : UserInstr.Prefix.OperandRead i s n b P)
    (rest : ∀ x j, P x → MoveStep i s j (k x)) :
    MoveStep i s n (b >>= k) := by
  obtain ⟨r,j,err,post,run⟩ := read
  cases r with
  | error e =>
    exact .inl (.inl ⟨e,j,.inl (err e rfl),fun z v => specM_bind_run_error _ _ (run z v)⟩)
  | ok x => exact (rest x j (post x rfl)).lift (fun z v => specM_bind_run _ _ (run z v))

theorem read (b : SM α) (k : α → SM Unit) (rd : UserInstr.Prefix.Reads i s n b)
    (rest : ∀ x j, MoveStep i s j (k x)) : MoveStep i s n (b >>= k) := by
  obtain ⟨r,j,err,run⟩ := rd
  exact bind _ _ (P := fun _ => True) ⟨r,j,err,fun _ _ => trivial,run⟩ (fun x l _ => rest x l)

theorem guard (p : Prop) [Decidable p] (k : Unit → SM Unit)
    (rest : MoveStep i s n (k ())) :
    MoveStep i s n (if p then liftM Report_Invalid_Opcode >>= k else k ()) := by
  split
  · exact .inl (.inl ⟨_,n,.inr rfl,fun _ _ => rfl⟩)
  · exact rest

theorem next (ip : Addr) (k : Unit → SM Unit) (can : Canonical ip)
    (tail : StackRun i {afterFetches s n with Next_IP := ip} (k ())) :
    MoveStep i s n (modify ({ · with Next_IP := ip }) >>= k) :=
  .inl (.form can (StackForm.ofRun false (fun _ _ => rfl) tail))

theorem load [inst : Bindings] (h : AccessState inst i (afterFetches s n))
    (hs : SegmentOK seg off a) {w : Nat} (width : Width w)
    (kind : Memory_Access_Type) (valid : kind = .Memory_Read ∨ kind = .Memory_Read_Modify_Write)
    (lock : Bool) (rmw : lock = true → kind = .Memory_Read_Modify_Write)
    (clear : UserInstr.BusLockOff s) (ip : Addr) (can : Canonical ip)
    (k : BitVec w → Unit → SM Unit)
    (tail : ∀ x, StackRun i {dataAccess (afterFetches s n) "load" with Next_IP := ip} (k x ())) :
    MoveStep i s n (Logical_Mem_Read seg off w kind .Normal_Alignment lock >>= fun x =>
      modify ({ · with Next_IP := ip }) >>= k x) := by
  rcases UserAccess.read h.hardware h.holes h.backed hs width .Normal_Alignment kind valid
      lock rmw (fun _ => clear) with ⟨e,err,bad⟩ | ⟨x,rd⟩
  · exact .inr ⟨e,n,err,fun _ v => specM_bind_run_error _ _ (bad _ (variantAfter v n))⟩
  obtain ⟨r,regs,o,ev,ops,hc,f,run⟩ := tail x
  refine .inl (.inr ⟨r,ip,regs,o,ev ++ ["load"],ops,can,hc,f,?_⟩)
  intro z v
  refine (specM_bind_run _ _ (rd _ (variantAfter v n))).trans ?_
  refine (run _ (variantNext (variantLoad (variantAfter v n)) ip)).trans ?_
  simp only [stackOut,List.map_append,List.append_assoc]
  rfl

end MoveStep
end Kernel.Proofs.Direct.UserAccess

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec UserAccess
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {c : Instruction_Context}
    {ip : Addr} {x : BitVec 8} {n j k : Nat} {keep esc : Bool}

theorem Opcode.moveStep (op : Opcode i s esc c ip x n j keep) (d : DecoderState inst i s)
    {act : Prefix.SM Unit} (step : MoveStep i s k act)
    (decode : ∀ z, Prefix.Variant i s z → (decoder esc ip c).run (afterFetches z n) =
      some (act.run (afterFetches z k))) : PathReplay i s := by
  rcases step with (⟨e,l,bad,fail⟩ | ⟨r,next,regs,o,ev,ops,can,hc,f,run⟩) | ⟨e,l,err,fail⟩
  · have fault : ∃ info : Exception_Info, e = .raised (.Exception_Info info) ∧
        (info.vector = GP_Exception ∨ info.vector = PF_Exception ∨ info.vector = UD_Exception) := by
      rcases bad with ⟨info,rfl,vec⟩|rfl
      · exact ⟨info,rfl,vec.imp_right Or.inl⟩
      · exact ⟨⟨UD_Exception,0,0⟩,rfl,.inr (.inr rfl)⟩
    obtain ⟨info,rfl,vec⟩ := fault
    exact (FullReplay.fault d.ready l info vec fun z v =>
      op.error v ((decode z v).trans (congrArg some (fail z v)))).path
  · let u : Regs := {Regs.linear s next s.RFLAGS with regs := regs}
    let eff : MemEffect := ⟨o,ev,ops⟩
    have replay (z : BusCpu) (v : Prefix.Variant i s z) :
        (decoder esc ip c).run (afterFetches z n) = some (r,u.apply (eff.apply z)) := by
      refine (decode z v).trans (congrArg some ((run z v).trans ?_))
      obtain ⟨_,_,_,_,rfl⟩ := v
      rfl
    cases r with
    | error e => exact (op.memoryFault d u (.refl _) eff hc (f e rfl) replay).path
    | ok y =>
      cases y
      exact (op.memory d u (.refl _) eff hc (.straight rfl can) replay).path
  · let eff : MemEffect := ⟨(afterFetches (afterFetches s l) 1).oracle,[],[]⟩
    refine (op.memoryFault d (Regs.linear s s.Next_IP s.RFLAGS) (.refl _) eff
      (by simp [eff,Confined]) err ?_).path
    intro z v
    rw [decode z v,fail z v]
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl

end Kernel.Proofs.Direct.UserInstr
