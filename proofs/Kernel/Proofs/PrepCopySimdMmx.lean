import Kernel.Proofs.PrepCopySimdMemory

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
variable {op : Opcode i s true c ip x n j keep} {target : Addr}

theorem Selected.checkPending (d : DecoderState inst i s)
    {f : Unit → Fx.Action Unit} (cont : Selected op k (f ())) :
    Selected op k (FP87.Check_For_Pending_Unmasked_Floating_Point_Exceptions >>= f) := by
  by_cases es : fswES s.FP87_Status = 0
  · refine Selected.step () ?_ cont
    intro z v
    obtain ⟨_,_,_,_,rfl⟩ := v
    exact checkPending_run _ es
  · intro decode
    let t := afterFetches s k
    refine Fx.fault_replay (err := Fx.mf) op d.ready t (Fx.noData t) false (.refl _) id
      (Fx.noData_confined _ _) (.trap ⟨MF_Exception,0,0⟩ (by decide)) ?_
    intro z v
    rw [decode z v]
    apply congrArg some
    have raised : FP87.Check_For_Pending_Unmasked_Floating_Point_Exceptions.run
        (afterFetches z k) = (.error Fx.mf,afterFetches z k) := by
      apply Fx.pending
      · obtain ⟨_,_,_,_,rfl⟩ := v
        exact d.hardware.machine.cr0
      · obtain ⟨_,_,_,_,rfl⟩ := v
        exact es
    refine (specM_bind_run_error _ f raised).trans ?_
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl

def resetTop (s : BusCpu) : BusCpu := {s with FP87_Status := mmxStatus s.FP87_Status}

def Tops (_op : Opcode i s true c ip x n j keep) (k : Nat) (act : Fx.Action Unit) : Prop :=
  (∀ z, Prefix.Variant i s z →
    (decoder true ip c).run (afterFetches z n) =
      some (act.run (resetTop (afterFetches z k)))) → PathReplay i s

def prepared (s : BusCpu) (k : Nat) (target : Addr) : BusCpu :=
  {resetTop (afterFetches s k) with Next_IP := target}

def Tagged (_op : Opcode i s true c ip x n j keep) (k : Nat) (target : Addr)
    (act : Fx.Action Unit) : Prop :=
  (∀ z, Prefix.Variant i s z →
    (decoder true ip c).run (afterFetches z n) =
      some (act.run (prepared z k target))) → PathReplay i s

theorem Selected.pending (d : DecoderState inst i s) {act : Fx.Action Unit}
    (cont : Tops op k act) :
    Selected op k (do
      FP87.Check_For_Pending_Unmasked_Floating_Point_Exceptions
      FP87_Status.setTOP 0
      act) := by
  apply Selected.checkPending d
  intro decode
  apply cont
  intro z v
  exact (decode z v).trans
    (congrArg some (specM_bind_run _ (fun _ => act) (fp87StatusSetTOP_run _)))

theorem Tops.next {f : Unit → Fx.Action Unit} (cont : Tagged op k target (f ())) :
    Tops op k (modify ({ · with Next_IP := target }) >>= f) := by
  intro decode
  apply cont
  intro z v
  exact (decode z v).trans (congrArg some
    (specM_bind_run (modify ({ · with Next_IP := target })) f
      (s := resetTop (afterFetches z k)) (value := ()) (t := prepared z k target) rfl))

theorem Tagged.lift {α : Type} {act : Except (Runtime.Error Empty) α}
    {v : α} {f : α → Fx.Action Unit} (eq : act = .ok v) (cont : Tagged op k target (f v)) :
    Tagged op k target (liftM act >>= f) := by
  intro decode
  apply cont
  intro z h
  exact (decode z h).trans (congrArg some
    (specM_bind_run _ f (liftM_run_of_ok eq (prepared z k target))))

omit inst in
theorem prepared_variant (v : Prefix.Variant i s z) (k : Nat) (target : Addr) :
    Prefix.Variant i (prepared s k target) (prepared z k target) := by
  obtain ⟨st,m,ev,agree,rfl⟩ := v
  exact ⟨st,m,ev,agree,rfl⟩

omit inst in
theorem dataStop {e : Prefix.Error} (h : UserAccess.DataFault e) : Fx.Stops e := by
  obtain ⟨info,rfl,v⟩ := h
  apply Fx.Stops.trap
  rcases v with v|v|v|v <;> rw [v] <;> decide

def Stored (_op : Opcode i s true c ip x n j keep) (k : Nat) (target : Addr) : Prop :=
  ∀ ops, UserAccess.Confined i ops →
    (∀ z, Prefix.Variant i s z →
      (decoder true ip c).run (afterFetches z n) =
        some (.ok (),{UserAccess.afterStore (prepared z k target) ops with FP87_Tag_Word := 0})) →
    PathReplay i s

theorem Tagged.access (d : DecoderState inst i s) {seg : Segment} {a pa : Addr}
    (hs : UserAccess.SegmentOK seg a pa) {size : Nat} (w : UserAccess.Width size)
    (value : BitVec size) (alignment : Memory_Alignment_Type) (nt : Bool)
    (done : Stored op k target) :
    Tagged op k target (do
      Logical_Mem_Write (size := size) seg a value alignment false false .Memory_Type_Unknown nt
      FP87_Tag_Word.assign (← Std.Bits.Zero 16)) := by
  intro decode
  have source : UserAccess.AccessState inst i s := ⟨d.hardware,d.memory.holes,d.memory.slots i⟩
  have here : UserAccess.AccessState inst i (prepared s k target) := source.transfer rfl rfl
  rcases UserAccess.write here.hardware here.holes here.backed hs w value alignment false false
      .Memory_Type_Unknown nt with ⟨e,err,bad⟩|⟨ops,confined,good⟩
  · let t := afterFetches (prepared s k target) 1
    refine Fx.fault_replay op d.ready t (Fx.noData t) false (.refl _) id
      (Fx.noData_confined _ _) (dataStop err) ?_
    intro z v
    rw [decode z v]
    apply congrArg some
    refine (specM_bind_run_error _ _ (bad _ (prepared_variant v k target))).trans ?_
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl
  · apply done ops confined
    intro z v
    rw [decode z v]
    apply congrArg some
    spec_bind_with (good _ (prepared_variant v k target))
    rfl

end FxMove
end Kernel.Proofs.Direct.UserInstr
