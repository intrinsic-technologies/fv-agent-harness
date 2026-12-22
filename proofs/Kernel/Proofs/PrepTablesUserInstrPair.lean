import Kernel.Proofs.PrepTablesUserInstrAddress

namespace Kernel.Proofs.Direct.UserInstr.TableCase
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec UserAccess
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {i : Fin 16} {s z : BusCpu} {c : Instruction_Context} {ip next : Addr}
  {m : BitVec 8} {n j k l : Nat} {keep : Bool} {seg : Segment} {a pa pb : Addr}
  {xs ys : Stores}

theorem combined (first : Confined i xs) (second : Confined i ys) : Confined i (xs ++ ys) := by
  intro x hx
  exact (List.mem_append.mp hx).elim (first x) (second x)

def bothEffects (s : BusCpu) (l : Nat) (xs ys : Stores) : MemEffect :=
  ⟨(afterStore (afterStore (afterFetches s l) xs) ys).oracle,["store","store"],xs ++ ys⟩

theorem bothApplied (v : Prefix.Variant i s z) (l : Nat) (next : Addr) (xs ys : Stores) :
    (Regs.linear s next s.RFLAGS).apply ((bothEffects s l xs ys).apply z) =
      afterStore (afterStore {afterFetches z l with Next_IP := next} xs) ys := by
  obtain ⟨_,_,_,_,rfl⟩ := v
  simp only [bothEffects,MemEffect.apply,afterStore,UserAccess.storeBytes,List.foldl_append,
    Regs.linear,Regs.apply,afterFetches,dataAccess,perturb,swap,List.map_cons,List.map_nil,
    List.cons_append,List.nil_append]

def firstEffect (s : BusCpu) (l : Nat) (xs : Stores) : MemEffect :=
  ⟨(afterFetches (afterStore (afterFetches s l) xs) 1).oracle,["store"],xs⟩

theorem firstApplied (v : Prefix.Variant i s z) (l : Nat) (next : Addr) (xs : Stores) :
    (Regs.linear s next s.RFLAGS).apply ((firstEffect s l xs).apply z) =
      afterFetches (afterStore {afterFetches z l with Next_IP := next} xs) 1 := by
  obtain ⟨_,_,_,_,rfl⟩ := v
  simp only [firstEffect,MemEffect.apply,afterStore,Regs.linear,Regs.apply,afterFetches,
    dataAccess,perturb,swap,List.map_cons,List.map_nil,List.cons_append,List.nil_append]

variable [inst : Bindings]

def writeBase (seg : Segment) (a base : Addr) : Walk.Action Unit :=
  Logical_Mem_Write (size := 64) seg (BitVec.add a 2#64) base .Normal_Alignment false false
    .Memory_Type_Unknown false

def writePair (seg : Segment) (a : Addr) (limit : BitVec 16) (base : Addr) : Walk.Action Unit :=
  Logical_Mem_Write (size := 16) seg a limit .Normal_Alignment false false .Memory_Type_Unknown false
    >>= fun _ => writeBase seg a base

theorem storeBase (h : TableCase i s .group7 c ip m n j k keep) (d : DecoderState inst i s)
    (second : SegmentOK seg (BitVec.add a 2#64) pb)
    (l : Nat) (canon : Canonical next) (base : Addr) (first : Confined i xs)
    (run : ∀ z, Prefix.Variant i s z →
      (decoder true ip c).run (afterFetches z n) =
        some ((writeBase seg a base).run (afterStore {afterFetches z l with Next_IP := next} xs))) :
    FullReplay i s := by
  have src : AccessState inst i s := ⟨d.hardware,d.memory.holes,d.memory.slots i⟩
  have state := ((src.after l).next next).store first
  let u := Regs.linear s next s.RFLAGS
  rcases UserAccess.write state.hardware state.holes state.backed second
    (n := 64) (.inr (.inr (.inr (.inl rfl)))) base .Normal_Alignment false false .Memory_Type_Unknown false
      with ⟨e,err,bad⟩|⟨ys,confined,good⟩
  · refine h.op.memoryFault d u (.refl _) (firstEffect s l xs) first err ?_
    intro z v
    have post := variantStore (variantNext (variantAfter v l) next) first
    refine (run z v).trans ((congrArg some (bad _ post)).trans ?_)
    exact congrArg (fun t => some (Except.error e,t)) (firstApplied v l next xs).symm
  · refine h.op.memory d u (.refl _) (bothEffects s l xs ys)
      (combined first confined) (.straight rfl canon) ?_
    intro z v
    have post := variantStore (variantNext (variantAfter v l) next) first
    refine (run z v).trans ((congrArg some (good _ post)).trans ?_)
    exact congrArg (fun t => some (Except.ok (),t)) (bothApplied v l next xs ys).symm

theorem storePair (h : TableCase i s .group7 c ip m n j k keep) (d : DecoderState inst i s)
    (first : SegmentOK seg a pa) (second : SegmentOK seg (BitVec.add a 2#64) pb)
    (l : Nat) (canon : Canonical next) (limit : BitVec 16) (base : Addr)
    (run : ∀ z, Prefix.Variant i s z →
      (decoder true ip c).run (afterFetches z n) =
        some ((writePair seg a limit base).run {afterFetches z l with Next_IP := next})) :
    FullReplay i s := by
  have src : AccessState inst i s := ⟨d.hardware,d.memory.holes,d.memory.slots i⟩
  have state := (src.after l).next next
  rcases UserAccess.write state.hardware state.holes state.backed first
    (n := 16) (.inr (.inl rfl)) limit .Normal_Alignment false false .Memory_Type_Unknown false
      with ⟨e,err,bad⟩|⟨xs,confined,good⟩
  · let eff : MemEffect := ⟨(afterFetches (afterFetches s l) 1).oracle,[],[]⟩
    refine h.op.memoryFault d (Regs.linear s next s.RFLAGS) (.refl _) eff
      (by intro x hx; cases hx) err ?_
    intro z v
    have post := variantNext (variantAfter v l) next
    refine (run z v).trans ((congrArg some
      (specM_bind_run_error _ (fun _ => writeBase seg a base) (bad _ post))).trans ?_)
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl
  · refine h.storeBase d second l canon base confined ?_
    intro z v
    exact (run z v).trans (congrArg some (specM_bind_run _ (fun _ => writeBase seg a base)
      (good _ (variantNext (variantAfter v l) next))))

theorem addressPair (h : TableCase i s .group7 c ip m n j k keep) (d : DecoderState inst i s)
    (extra : OperandState s) (hm : m.extractLsb' 6 2 ≠ 3#2)
    (f : Segment → Addr → Addr → Walk.Action Unit) (form : h.Route k (addrForm ip c m f)) :
    FullReplay i s ∨ ∃ seg a next pa pb l, Canonical next ∧ SegmentOK seg a pa ∧
      SegmentOK seg (BitVec.add a 2#64) pb ∧ h.Route l (f seg a next) := by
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
    obtain ⟨pa,first⟩ := extra.segment d h.op.legacy which a
    obtain ⟨pb,second⟩ := extra.segment d h.op.legacy which (BitVec.add a 2#64)
    refine .inr ⟨seg,a,next,pa,pb,l,?_,first,second,?_⟩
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

end Kernel.Proofs.Direct.UserInstr.TableCase
