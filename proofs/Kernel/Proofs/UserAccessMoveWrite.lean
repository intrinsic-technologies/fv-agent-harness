import Kernel.Proofs.UserAccessMoveRun

namespace Kernel.Proofs.Direct.UserAccess
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open UserInstr.Prefix (SM Variant)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false
set_option pp.maxSteps 350

def MoveWidth (w : Int) : Prop := w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64

def GprOnly (act : SM Unit) : Prop :=
  ∀ s : BusCpu, ∃ regs, ∀ z : BusCpu, In64BitMode z → z.GPR = s.GPR →
    act.run z = (.ok (),{z with GPR := regs})

variable {w : Int} {act : SM Unit} {i : Fin 16} {s : BusCpu} {n : Nat} {α : Type}
  {seg : Segment} {a off ip : Addr}

theorem MoveWidth.nat (h : MoveWidth w) : ∃ m : Nat, Width m ∧ w = m := by
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨8,.inl rfl,rfl⟩
  · exact ⟨16,.inr (.inl rfl),rfl⟩
  · exact ⟨32,.inr (.inr (.inl rfl)),rfl⟩
  · exact ⟨64,.inr (.inr (.inr (.inl rfl))),rfl⟩

theorem GprOnly.done : GprOnly (pure ()) := by
  intro s
  refine ⟨s.GPR,?_⟩
  intro z _ eq
  rw [← eq]
  rfl

theorem GprOnly.wide (r : BitVec 5) (width : MoveWidth w) (v : Runtime.Bits w) :
    GprOnly (Write_GPR (size := w) r v) := by
  intro s
  refine ⟨Vector.set s.GPR (gprIndex r) (mergeGPR w.toNat v s.GPR[gprIndex r]),?_⟩
  intro z mode eq
  rw [writeGPR_run _ _ w width _ mode,eq]

theorem GprOnly.byte (r : BitVec 5) (rex : Bool) (v : BitVec 8) :
    GprOnly (Write_GPR8 r rex v) := by
  intro s
  refine ⟨((Operand.gpr8 r rex).write s v).GPR,?_⟩
  intro z mode eq
  rw [writeGPR8_run_gpr8 _ _ _ _ mode]
  unfold Operand.gpr8
  split <;> simp only [Operand.write,eq] <;> rfl

theorem GprOnly.seq (b : SM Unit) (k : Unit → SM Unit) (first : GprOnly b)
    (second : GprOnly (k ())) : GprOnly (b >>= k) := by
  intro s
  obtain ⟨regs,run⟩ := first s
  obtain ⟨out,rest⟩ := second {s with GPR := regs}
  refine ⟨out,?_⟩
  intro z mode eq
  exact (specM_bind_run _ _ (run z mode eq)).trans
    (rest _ (mode.of_cs_lma_eq rfl rfl) rfl)

theorem GprOnly.stack [inst : Bindings] (h : AccessState inst i s) (only : GprOnly act) :
    StackRun i s act := by
  obtain ⟨regs,run⟩ := only s
  refine ⟨.ok (),regs,s.oracle,[],[],by simp [Confined],fun _ eq => by contradiction,?_⟩
  rintro z ⟨_,_,_,_,rfl⟩
  exact run _ (in64BitMode_of_flatCode64 h.hardware.flat h.hardware.machine.lma) rfl

theorem StackRun.step (b : SM α) (k : α → SM Unit) (x : α)
    (ok : ∀ z, b.run z = (.ok x,z)) (rest : StackRun i s (k x)) :
    StackRun i s (b >>= k) := by
  obtain ⟨r,regs,o,ev,ops,hc,f,run⟩ := rest
  exact ⟨r,regs,o,ev,ops,hc,f,fun z hz => (specM_bind_run _ _ (ok _)).trans (run z hz)⟩

private theorem variantMode [inst : Bindings] (h : AccessState inst i s)
    {z : BusCpu} (hz : Variant i s z) : In64BitMode z := by
  obtain ⟨_,_,_,_,rfl⟩ := hz
  exact in64BitMode_of_flatCode64 h.hardware.flat h.hardware.machine.lma

set_option backward.isDefEq.lazyWhnfCore false in
private theorem storedGpr [inst : Bindings] (h : AccessState inst i s) (k : Unit → SM Unit)
    (last : GprOnly (k ())) {ops : Stores} (hc : Confined i ops)
    (ok : ∀ z, Variant i s z → act.run z = (.ok (),afterStore z ops)) :
    StackRun i s (act >>= k) := by
  obtain ⟨regs,run⟩ := last s
  refine ⟨.ok (),regs,(afterStore s ops).oracle,["store"],ops,hc,fun _ eq => by contradiction,?_⟩
  intro z hz
  refine (specM_bind_run act k (ok z hz)).trans ?_
  have vz := variantStore hz hc
  have mz := variantMode (h.store hc) vz
  refine (run (afterStore z ops) mz (vz.gpr 0)).trans ?_
  obtain ⟨_,_,_,_,rfl⟩ := hz
  rfl

theorem StackRun.storeThen [inst : Bindings] (h : AccessState inst i s)
    (hs : SegmentOK seg off a) (width : MoveWidth w) (v : Runtime.Bits w)
    (release nt : Bool) (k : Unit → SM Unit) (last : GprOnly (k ())) :
    StackRun i s (Logical_Mem_Write (size := w) seg off v .Normal_Alignment release false
      .Memory_Type_Unknown nt >>= k) := by
  obtain ⟨m,wm,rfl⟩ := width.nat
  rcases write h.hardware h.holes h.backed hs wm v .Normal_Alignment release false
      .Memory_Type_Unknown nt with ⟨e,err,fail⟩ | ⟨ops,hc,ok⟩
  · exact .failure e 464 err (fun z hz => specM_bind_run_error _ k (fail z hz))
  · exact storedGpr h k last hc ok

theorem StackRun.store [inst : Bindings] (h : AccessState inst i s)
    (hs : SegmentOK seg off a) (width : MoveWidth w) (v : Runtime.Bits w) (nt : Bool) :
    StackRun i s (Logical_Mem_Write (size := w) seg off v .Normal_Alignment false false
      .Memory_Type_Unknown nt) := by
  obtain ⟨r,regs,o,ev,ops,hc,f,run⟩ := storeThen h hs width v false nt (fun _ => pure ()) .done
  exact ⟨r,regs,o,ev,ops,hc,f,fun z hz => (specM_bind_pure_unit_run _ z).symm.trans (run z hz)⟩

theorem MoveStep.loadWidth [inst : Bindings] (h : AccessState inst i (afterFetches s n))
    (hs : SegmentOK seg off a) (width : MoveWidth w)
    (kind : Memory_Access_Type) (valid : kind = .Memory_Read ∨ kind = .Memory_Read_Modify_Write)
    (lock : Bool) (rmw : lock = true → kind = .Memory_Read_Modify_Write)
    (clear : UserInstr.BusLockOff s) (ip : Addr) (can : UserInstr.Canonical ip)
    (k : Runtime.Bits w → Unit → SM Unit)
    (tail : ∀ x, StackRun i {dataAccess (afterFetches s n) "load" with Next_IP := ip} (k x ())) :
    MoveStep i s n (Logical_Mem_Read seg off w kind .Normal_Alignment lock >>= fun x =>
      modify ({ · with Next_IP := ip }) >>= k x) := by
  obtain ⟨m,wm,rfl⟩ := width.nat
  exact load h hs wm kind valid lock rmw clear ip can k tail

theorem MoveStep.byte (mode : UserInstr.Prefix.Mode s) (r : BitVec 5) (rex : Bool)
    (k : BitVec 8 → SM Unit) (rest : ∀ x, MoveStep i s n (k x)) :
    MoveStep i s n (Read_GPR8 r rex >>= k) := by
  refine (rest ((Operand.gpr8 r rex).read s)).lift ?_
  intro z hz
  refine (specM_bind_run _ _ (readGPR8_run_gpr8 _ _ _ (mode.after hz n))).trans ?_
  obtain ⟨_,_,_,_,rfl⟩ := hz
  unfold Operand.gpr8
  split <;> rfl

theorem MoveStep.wide (mode : UserInstr.Prefix.Mode s) (r : BitVec 5) (width : MoveWidth w)
    (k : Runtime.Bits w → SM Unit) (rest : ∀ x, MoveStep i s n (k x)) :
    MoveStep i s n (Read_GPR r w >>= k) := by
  refine (rest (s.GPR[gprIndex r].setWidth w.toNat)).lift ?_
  intro z hz
  unfold MoveWidth at width
  rw [specM_bind_run _ _ (readGPR_run _ _ _ (by omega) (by omega) (mode.after hz n)),hz.gpr]

end Kernel.Proofs.Direct.UserAccess
