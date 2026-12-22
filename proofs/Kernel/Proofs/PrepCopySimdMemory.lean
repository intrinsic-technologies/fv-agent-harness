import Kernel.Proofs.PrepCopySimdAddress

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false
set_option backward.isDefEq.lazyWhnfCore false

variable [inst : Bindings] {i : Fin 16} {s z : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j k : Nat} {x b : BitVec 8} {keep : Bool}

namespace FxMove
variable {op : Opcode i s true c ip x n j keep}
  {seg : Segment} {target a pa : Addr} {size : Nat}

def Loaded (_op : Opcode i s true c ip x n j keep) (k : Nat) (act : Fx.Action Unit) : Prop :=
  (∀ z, Prefix.Variant i s z →
    (decoder true ip c).run (afterFetches z n) =
      some (act.run (dataAccess (afterFetches z k) "load"))) → PathReplay i s

theorem Selected.read (d : DecoderState inst i s)
    (hs : UserAccess.SegmentOK seg a pa) (w : UserAccess.Width size)
    (alignment : Memory_Alignment_Type) {f : BitVec size → Fx.Action Unit}
    (cont : ∀ value, Loaded op k (f value)) :
    Selected op k (Logical_Mem_Read seg a size .Memory_Read alignment false >>= f) := by
  intro decode
  have source : UserAccess.AccessState inst i s := ⟨d.hardware,d.memory.holes,d.memory.slots i⟩
  have here := source.after k
  rcases UserAccess.read here.hardware here.holes here.backed hs w alignment .Memory_Read
      (.inl rfl) false (by simp) (by simp) with ⟨e,err,bad⟩|⟨value,ok⟩
  · let u := Regs.linear s s.Next_IP s.RFLAGS
    let eff : MemEffect := ⟨(afterFetches (afterFetches s k) 1).oracle,[],[]⟩
    refine (op.memoryFault d u (.refl _) eff (by intro _ hx; cases hx) err ?_).path
    intro z v
    rw [decode z v]
    apply congrArg some
    refine (specM_bind_run_error _ f (bad _ (UserAccess.variantAfter v k))).trans ?_
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl
  · apply cont value
    intro z v
    exact (decode z v).trans (congrArg some (specM_bind_run _ f (ok _ (UserAccess.variantAfter v k))))

def Advanced (_op : Opcode i s true c ip x n j keep) (k : Nat) (target : Addr)
    (act : Fx.Action Unit) : Prop :=
  (∀ z, Prefix.Variant i s z →
    (decoder true ip c).run (afterFetches z n) =
      some (act.run {afterFetches z k with Next_IP := target})) → PathReplay i s

theorem Selected.next {f : Unit → Fx.Action Unit} (cont : Advanced op k target (f ())) :
    Selected op k (modify ({ · with Next_IP := target }) >>= f) := by
  intro decode
  apply cont
  intro z v
  exact (decode z v).trans (congrArg some
    (specM_bind_run (modify ({ · with Next_IP := target })) f (s := afterFetches z k) (value := ())
      (t := {afterFetches z k with Next_IP := target}) rfl))

theorem Advanced.lift {α : Type} {act : Except (Runtime.Error Empty) α}
    {v : α} {f : α → Fx.Action Unit} (eq : act = .ok v) (cont : Advanced op k target (f v)) :
    Advanced op k target (liftM act >>= f) := by
  intro decode
  apply cont
  intro z h
  exact (decode z h).trans (congrArg some
    (specM_bind_run _ f (liftM_run_of_ok eq {afterFetches z k with Next_IP := target})))

theorem Advanced.store (d : DecoderState inst i s)
    (hs : UserAccess.SegmentOK seg a pa) (canon : Canonical target) (w : UserAccess.Width size)
    (v : BitVec size) (alignment : Memory_Alignment_Type) (nt : Bool) :
    Advanced op k target (Logical_Mem_Write (size := size) seg a v alignment false false
      .Memory_Type_Unknown nt) := by
  intro decode
  have source : UserAccess.AccessState inst i s := ⟨d.hardware,d.memory.holes,d.memory.slots i⟩
  have here := (source.after k).next target
  let u := Regs.linear s target s.RFLAGS
  rcases UserAccess.write here.hardware here.holes here.backed hs w v alignment false false
      .Memory_Type_Unknown nt with ⟨e,err,bad⟩|⟨ops,confined,good⟩
  · let eff : MemEffect := ⟨(afterFetches (afterFetches s k) 1).oracle,[],[]⟩
    refine (op.memoryFault d u (.refl _) eff (by intro _ hx; cases hx) err ?_).path
    intro z hz
    refine (decode z hz).trans ((congrArg some
      (bad _ (UserAccess.variantNext (UserAccess.variantAfter hz k) target))).trans ?_)
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl
  · let eff : MemEffect := ⟨(dataAccess (afterFetches s k) "store").oracle,["store"],ops⟩
    refine (op.memory d u (.refl _) eff confined (.straight rfl canon) ?_).path
    intro z hz
    refine (decode z hz).trans ((congrArg some
      (good _ (UserAccess.variantNext (UserAccess.variantAfter hz k) target))).trans ?_)
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl

end FxMove
end Kernel.Proofs.Direct.UserInstr
