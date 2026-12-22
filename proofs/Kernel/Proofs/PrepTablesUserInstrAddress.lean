import Kernel.Proofs.PrepTablesUserInstrDecode
import Kernel.Proofs.PrepTablesUserInstrAssign
import Kernel.Proofs.UserInstrAddress
import Kernel.Proofs.UserAccessChain
import X86Proofs.Step.Address

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

namespace TableCase

def addrForm [Bindings] (ip : Addr) (c : Instruction_Context) (m : BitVec 8)
    (f : Segment → Addr → Addr → Walk.Action Unit) : Walk.Action Unit := do
  let (off,seg,next,rip,_) ← Effective_Address c.address_size c
    (m.extractLsb' 6 2) (m.extractLsb' 0 3) 1 (BitVec.add ip 2#64)
  let a ← Handle_RIP_Relative_Address c.address_size rip off next
  f seg a next

variable [inst : Bindings] {i : Fin 16} {s z : BusCpu} {c : Instruction_Context}
  {ip : Addr} {m : BitVec 8} {n j k l : Nat} {keep : Bool} {g : TableOp}

def Route (_h : TableCase i s g c ip m n j k keep) (l : Nat) (a : Walk.Action Unit) : Prop :=
  ∀ z, Prefix.Variant i s z →
    (decoder g.escape ip c).run (afterFetches z n) = some (a.run (afterFetches z l))

theorem invalid (h : TableCase i s g c ip m n j k keep) (d : DecoderState inst i s)
    (l : Nat) (run : ∀ z, Prefix.Variant i s z →
      (decoder g.escape ip c).run (afterFetches z n) = some (.error Prefix.ud,afterFetches z l)) :
    FullReplay i s :=
  .fault d.ready l ⟨UD_Exception,0,0⟩ (.inr (.inr rfl)) fun z v => h.op.error v (run z v)

theorem next (h : TableCase i s g c ip m n j k keep) (d : DecoderState inst i s) :
    Canonical (BitVec.add ip 2#64) := Canonical.next (h.op.low d) (k := 2) (by decide)

theorem relative (h : TableCase i s g c ip m n j k keep) (rip : Bool) (off next : Addr) :
    ∃ a, Handle_RIP_Relative_Address c.address_size rip off next = .ok a := by
  rcases h.op.legacy.address with sz|sz <;> rw [sz]
  · exact ⟨_,handleRIPRelativeAddress32_run rip off next⟩
  · exact ⟨_,handleRIPRelativeAddress64_run rip off next⟩

theorem address (h : TableCase i s g c ip m n j k keep) (d : DecoderState inst i s)
    (extra : OperandState s) (hm : m.extractLsb' 6 2 ≠ 3)
    (f : Segment → Addr → Addr → Walk.Action Unit) (form : h.Route k (addrForm ip c m f)) :
    FullReplay i s ∨ ∃ seg a next pa l,
      Canonical next ∧ UserAccess.SegmentOK seg a pa ∧ h.Route l (f seg a next) := by
  obtain ⟨r,l,fail,good,run⟩ := d.address h.op.legacy k (BitVec.add ip 2#64)
    (m.extractLsb' 6 2) (m.extractLsb' 0 3) 1 hm
  cases r with
  | error e =>
    obtain ⟨info,rfl,vec⟩ := fail e rfl
    refine .inl (.fault d.ready l info (vec.imp_right Or.inl) ?_)
    intro z v
    apply h.op.error v
    rw [form z v]
    exact congrArg some (specM_bind_run_error _ _ (run z v))
  | ok val =>
    obtain ⟨off,seg,next,rip,rsp⟩ := val
    obtain ⟨which,p,bound,adv⟩ := good off seg next rip rsp rfl
    obtain ⟨a,rel⟩ := h.relative rip off next
    obtain ⟨pa,hs⟩ := extra.segment d h.op.legacy which a
    refine .inr ⟨seg,a,next,pa,l,?_,hs,?_⟩
    · rw [adv]
      change Canonical (ip + BitVec.ofNat 64 2 + BitVec.ofNat 64 p)
      rw [BitVec.add_assoc,← BitVec.ofNat_add]
      exact Canonical.next (h.op.low d) (by omega)
    · intro z v
      rw [form z v]
      apply congrArg some
      unfold addrForm
      spec_bind_with (run z v)
      spec_bind_with (liftM_run_of_ok rel (afterFetches z l))
      rfl

theorem read16 (h : TableCase i s g c ip m n j k keep) (d : DecoderState inst i s)
    {seg : Segment} {a pa : Addr} (hs : UserAccess.SegmentOK seg a pa)
    (f : Segment_Selector → Walk.Action Unit)
    (form : h.Route l (Logical_Mem_Read seg a 16 .Memory_Read .Normal_Alignment false >>= f)) :
    FullReplay i s ∨ ∃ v, ∀ z, Prefix.Variant i s z →
      (decoder g.escape ip c).run (afterFetches z n) =
        some ((f v).run (dataAccess (afterFetches z l) "load")) := by
  have src : UserAccess.AccessState inst i s :=
    ⟨d.hardware,d.memory.holes,d.memory.slots i⟩
  have atL := src.after l
  rcases UserAccess.read atL.hardware atL.holes atL.backed hs
    (n := 16) (.inr (.inl rfl)) .Normal_Alignment .Memory_Read (.inl rfl)
    false (by simp) (by simp) with ⟨e,err,bad⟩|⟨value,ok⟩
  · let u := Regs.linear s s.Next_IP s.RFLAGS
    let eff : MemEffect := ⟨(afterFetches (afterFetches s l) 1).oracle,[],[]⟩
    refine .inl (h.op.memoryFault d u (.refl _) eff (by intro x hx; cases hx) err ?_)
    intro z v
    rw [form z v]
    apply congrArg some
    refine (specM_bind_run_error _ f (bad _ (UserAccess.variantAfter v l))).trans ?_
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl
  · refine .inr ⟨value,?_⟩
    intro z v
    rw [form z v]
    exact congrArg some (specM_bind_run _ f (ok _ (UserAccess.variantAfter v l)))

end TableCase
end Kernel.Proofs.Direct.UserInstr
