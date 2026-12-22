import Kernel.Proofs.FxStateUserInstrAfter
import Kernel.Proofs.UserInstrImmByte
import Kernel.Proofs.UserInstrAddress

namespace Kernel.Proofs.Direct.UserInstr.Fx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 290000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {esc keep : Bool} {c : Instruction_Context}
  {ip : Addr} {x : BitVec 8} {n j k : Nat}

def Selected (_op : Opcode i s esc c ip x n j keep) (k : Nat) (m : Action Unit) : Prop :=
  ∀ z, Prefix.Variant i s z →
    (decoder esc ip c).run (afterFetches z n) = some (m.run (afterFetches z k))

def withAddress (ip : Addr) (c : Instruction_Context) (m : BitVec 2) (b : BitVec 3)
    (body : Segment → Addr → Addr → Action Unit) : Action Unit := do
  let (off,seg,next,rip,_) ← Effective_Address c.address_size c m b 1 ip
  let addr ← Handle_RIP_Relative_Address c.address_size rip off next
  body seg addr next

variable {op : Opcode i s esc c ip x n j keep}

theorem Selected.address {m : BitVec 2} {b : BitVec 3}
    {body : Segment → Addr → Addr → Action Unit}
    (sel : Selected op k (withAddress (BitVec.add ip 2#64) c m b body))
    (d : DecoderState inst i s) (extra : OperandState s) (md : m ≠ 3) :
    PathReplay i s ∨ ∃ seg off next l, Canonical next ∧
      (∀ a, ∃ p, UserAccess.SegmentOK seg a p) ∧ Selected op l (body seg off next) := by
  obtain ⟨r,l,bad,good,ea⟩ := d.address op.legacy k (BitVec.add ip 2#64) m b 1 md
  cases r with
  | error err =>
    refine .inl (op.fetchError d l (bad err rfl) ?_)
    intro z v
    rw [sel z v]
    unfold withAddress
    exact congrArg some (specM_bind_run_error _ _ (ea z v))
  | ok p =>
    obtain ⟨off,seg,next,rip,rsp⟩ := p
    obtain ⟨which,t,ht,eq⟩ := good _ _ _ _ _ rfl
    have can : Canonical next := by
      rw [eq]
      change Canonical (ip + BitVec.ofNat 64 2 + BitVec.ofNat 64 t)
      rw [BitVec.add_assoc,← BitVec.ofNat_add]
      exact Canonical.next (op.low d) (by omega)
    obtain ⟨a,run⟩ : ∃ a, Handle_RIP_Relative_Address c.address_size rip off next = .ok a := by
      rcases op.legacy.address with w|w
      · rw [w]; exact ⟨_,handleRIPRelativeAddress32_run _ _ _⟩
      · rw [w]; exact ⟨_,handleRIPRelativeAddress64_run _ _ _⟩
    refine .inr ⟨seg,a,next,l,can,extra.segment d op.legacy which,?_⟩
    intro z v
    rw [sel z v]
    apply congrArg some
    unfold withAddress
    refine (specM_bind_run _ _ (ea z v)).trans ?_
    simp only [run,liftM_ok,pure_bind]

def withTask (c : Instruction_Context) (body : Action Unit) : Action Unit := do
  if c.lock_prefix_present then liftM Report_Invalid_Opcode
  if !(← FP87.Is_Enabled) then liftM Report_Not_Available_Exception
  body

theorem Selected.task {body : Action Unit} (sel : Selected op k (withTask c body))
    (d : DecoderState inst i s) : PathReplay i s ∨ Selected op k body := by
  cases lock : c.lock_prefix_present
  · right
    intro z v
    rw [sel z v]
    apply congrArg some
    have ok : Prelude.CR0.SSEEnabled (afterFetches z k).CR0 := by
      obtain ⟨_,_,_,_,rfl⟩ := v
      change Prelude.CR0.SSEEnabled s.CR0
      rw [d.hardware.machine.cr0]
      exact ⟨rfl,rfl⟩
    unfold withTask
    simp only [lock,Bool.false_eq_true,↓reduceIte]
    exact (specM_bind_run _ _ (isEnabled_run ok)).trans rfl
  · refine .inl (op.locked d k ?_)
    intro z v
    rw [sel z v]
    unfold withTask
    rw [lock]
    rfl

theorem Selected.waiting {body : Action Unit}
    (sel : Selected op k (FP87.Check_For_Pending_Unmasked_Floating_Point_Exceptions >>= fun _ => body))
    (d : DecoderState inst i s) : PathReplay i s ∨ Selected op k body := by
  by_cases es : fswES s.FP87_Status = 0
  · right
    intro z v
    rw [sel z v]
    apply congrArg some
    have ok : fswES (afterFetches z k).FP87_Status = 0 := by
      obtain ⟨_,_,_,_,rfl⟩ := v
      exact es
    exact (specM_bind_run _ _ (checkPending_run _ ok)).trans rfl
  · let t := afterFetches s k
    refine .inl (fault_replay (err := mf) op d.ready t (noData t) false (.refl _) id
      (noData_confined i t) (.trap ⟨MF_Exception,0,0⟩ (by decide)) ?_)
    intro z v
    rw [sel z v]
    apply congrArg some
    obtain ⟨st,b,ev,_,rfl⟩ := v
    exact specM_bind_run_error _ _ (pending (afterFetches (perturb s st b ev) k)
      d.hardware.machine.cr0 es)

end Kernel.Proofs.Direct.UserInstr.Fx
