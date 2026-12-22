import Kernel.Proofs.UserInstrControlMemorySavePlan
import Kernel.Proofs.UserInstrControlMemoryRestore

namespace Kernel.Proofs.Direct.UserInstr.FxMove
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option pp.structureInstances false
set_option backward.isDefEq.lazyWhnfCore false

variable [inst : Bindings] {m : Ram} {i : Fin 16} {α β : Type} {o : X86.Runtime.Oracle}
  {X : BusCpu}

def Pre (m : Ram) (i : Fin 16) (o : X86.Runtime.Oracle) (X : BusCpu) : Prop :=
  UserAccess.Attempt inst m i X ∧ FlatCode64 X.CS ∧ X.CPL = 3 ∧ X.oracle = o

theorem Pre.reset (h : Pre m i o X) (o' : X86.Runtime.Oracle) :
    Pre m i o' {X with oracle := o'} :=
  ⟨⟨h.1.machine.transfer rfl,h.1.root,h.1.frame⟩,h.2.1,h.2.2.1,rfl⟩

theorem Pre.same (h : Pre m i o X) : X = {X with oracle := o} := by
  rw [← h.2.2.2]
  try rfl

def UniS (m : Ram) (i : Fin 16) (o : X86.Runtime.Oracle) (P : α → Prop) (a : Fx.Action α) :
    Prop :=
  ∃ (r : Except UserAccess.Fault α) (o' : X86.Runtime.Oracle),
    (∀ e, r = .error e → UserAccess.DataFault e) ∧ (∀ y, r = .ok y → P y) ∧
    ∀ X, Pre m i o X → a.run X = (r,{X with oracle := o'})

theorem UniS.bind {P : α → Prop} {Q : β → Prop} {a : Fx.Action α} {f : α → Fx.Action β}
    (ha : UniS m i o P a) (hf : ∀ y o1, P y → UniS m i o1 Q (f y)) :
    UniS m i o Q (a >>= f) := by
  obtain ⟨r,o1,bad,good,run⟩ := ha
  cases r with
  | error e =>
    exact ⟨.error e,o1,fun e' h => by cases h; exact bad e rfl,(fun _ h => (svNoErr h.symm).elim),
      fun X h => specM_bind_run_error _ _ (run X h)⟩
  | ok y =>
    obtain ⟨r',o2,bad',good',run'⟩ := hf y o1 (good y rfl)
    exact ⟨r',o2,bad',good',fun X h => (specM_bind_run _ _ (run X h)).trans (run' _ (h.reset o1))⟩

theorem UniS.bindk {P : β → Prop} {a : Fx.Action α} {f : α → Fx.Action β} (y : α)
    (run : ∀ X, Pre m i o X → a.run X = (.ok y,X)) (hf : UniS m i o P (f y)) :
    UniS m i o P (a >>= f) := by
  obtain ⟨r,o',bad,good,run'⟩ := hf
  exact ⟨r,o',bad,good,fun X h => (specM_bind_run _ _ (run X h)).trans (run' X h)⟩

theorem UniS.advance {P : β → Prop} {a : Fx.Action α} {f : α → Fx.Action β} (y : α)
    (o1 : X86.Runtime.Oracle) (run : ∀ X, Pre m i o X → a.run X = (.ok y,{X with oracle := o1}))
    (hf : UniS m i o1 P (f y)) : UniS m i o P (a >>= f) := by
  obtain ⟨r,o',bad,good,run'⟩ := hf
  exact ⟨r,o',bad,good,fun X h => (specM_bind_run _ _ (run X h)).trans (run' _ (h.reset o1))⟩

theorem UniS.bindu {P : β → Prop} {a : Fx.Action α} {f : α → Fx.Action β}
    (u : Uni m i a) (hf : ∀ y, UniS m i o P (f y)) : UniS m i o P (a >>= f) := by
  obtain ⟨r,bad,run⟩ := u
  cases r with
  | error e =>
    exact ⟨.error e,o,fun e' h => by cases h; exact bad e rfl,(fun _ h => (svNoErr h.symm).elim),
      fun X h => (specM_bind_run_error _ _ (run X h.1 h.2.1)).trans (congrArg _ h.same)⟩
  | ok y =>
    obtain ⟨r',o',bad',good',run'⟩ := hf y
    exact ⟨r',o',bad',good',fun X h => (specM_bind_run _ _ (run X h.1 h.2.1)).trans (run' X h)⟩

theorem UniS.keep {P : α → Prop} {a : Fx.Action α} (y : α) (hy : P y)
    (run : ∀ X, Pre m i o X → a.run X = (.ok y,X)) : UniS m i o P a :=
  ⟨.ok y,o,(fun _ h => (svNoErr h).elim),fun _ h => by cases h; exact hy,
    fun X h => (run X h).trans (congrArg _ h.same)⟩

theorem UniS.failb {P : β → Prop} {a : Fx.Action α} {f : α → Fx.Action β}
    (err : UserAccess.Fault) (bad : UserAccess.DataFault err)
    (run : ∀ X, Pre m i o X → a.run X = (.error err,X)) : UniS m i o P (a >>= f) :=
  ⟨.error err,o,fun e h => by cases h; exact bad,(fun _ h => (svNoErr h.symm).elim),
    fun X h => (specM_bind_run_error _ _ (run X h)).trans (congrArg _ h.same)⟩

theorem UniS.ite {P : α → Prop} (p : Prop) [Decidable p] {x y : Fx.Action α}
    (hx : p → UniS m i o P x) (hy : ¬p → UniS m i o P y) :
    UniS m i o P (if p then x else y) := by
  split
  · exact hx (by assumption)
  · exact hy (by assumption)

theorem UniS.getIte {P : β → Prop} {cnd : BusCpu → Bool} {A : BusCpu → Fx.Action β}
    {B : Fx.Action β} (hc : ∀ X, Pre m i o X → cnd X = false) (u : UniS m i o P B) :
    UniS m i o P (get >>= fun X => if cnd X = true then A X else B) := by
  obtain ⟨r,o',bad,good,run⟩ := u
  refine ⟨r,o',bad,good,fun X h => ?_⟩
  show (if cnd X = true then A X else B).run X = _
  split
  · rename_i h'
    exact absurd ((hc X h).symm.trans h') (by decide)
  · exact run X h

omit inst in
noncomputable def lg (o : X86.Runtime.Oracle) (seg : Segment) (off : Addr) (n : Nat) :
    Address_Translation :=
  { (logicalAddressFromOracle o seg 3 off).1 with num_bytes := (n / 8 : Nat) }

theorem svCreate {P : β → Prop} (seg : Segment) (off : Addr) {n : Nat} (w : UserAccess.Width n)
    {f : Address_Translation → Fx.Action β}
    (hf : UniS m i (oracleSkip o (464 * 1)) P (f (lg o seg off n))) :
    UniS m i o P (Create_Logical_Address seg off n >>= f) := by
  refine UniS.advance _ _ (fun X h => ?_) hf
  rw [UserAccess.create X seg off w]
  obtain ⟨_,_,hc,ho⟩ := h
  unfold UserAccess.logical lg afterFetches
  rw [hc,ho]

omit inst in
theorem svPadding :
    (Runtime.intRange 0 7).foldl (fun (p : BitVec 392) i =>
      Runtime.assignSlice p (i*49) 49 0) 0 = 0 := by decide +kernel

omit inst in
def Ends (v : Address_Translation × Address_Translation) : Prop :=
  UserAccess.User v.1 ∧ v.1.translation_cpl = 3 ∧ v.1.num_bytes = 16 ∧
  UserAccess.User v.2 ∧ v.2.translation_cpl = 3 ∧ v.2.num_bytes = 1

omit inst in
theorem svEnds (o o' : X86.Runtime.Oracle) (seg : Segment) (ea off a b : Addr) :
    Ends (UserAccess.linearize (lg o seg ea 128) a,UserAccess.linearize (lg o' seg off 8) b) :=
  ⟨⟨by unfold Is_User_Mode_Access; rfl,rfl⟩,rfl,rfl,⟨by unfold Is_User_Mode_Access; rfl,rfl⟩,rfl,rfl⟩

theorem svInit (env : FxState.Save.Canonical inst Uart.Bus) (tabs : UserAccess.Tables m i)
    (wide : Bool) {seg : Segment} {ea : Addr} {asz : Int} (hasz : asz = 32 ∨ asz = 64)
    (segOK : ∀ q, ∃ p, UserAccess.SegmentOK seg q p) (o : X86.Runtime.Oracle) :
    UniS m i o Ends (Emulate_FXSAVE_Initial_Addresses wide seg ea asz) := by
  have hc : (asz == 16 || asz == 32 || asz == 64) = true := by
    rcases hasz with h | h <;> rw [h] <;> rfl
  obtain ⟨a0,s0⟩ := segOK ea
  obtain ⟨o415,h415⟩ := rsOffset ea 415 asz hasz
  obtain ⟨a1,s1⟩ := segOK o415
  have w128 : UserAccess.Width 128 := by unfold UserAccess.Width; omega
  have w8 : UserAccess.Width 8 := by unfold UserAccess.Width; omega
  obtain ⟨q,hq⟩ : ∃ q, Is_Aligned (n := 64) a0 16 = .ok q := ⟨_,isAligned_eq a0 (by decide)⟩
  have ends := svEnds o (oracleSkip o (464 * 1)) seg ea o415 a0 a1
  obtain ⟨hu0,c0,n0,hu1,c1,n1⟩ := ends
  unfold Emulate_FXSAVE_Initial_Addresses
  refine UniS.bindk () (fun X _ => by rw [assert_of_true hc]; try rfl) ?_
  refine UniS.bindk () (fun X h => checkWritePermission_run_of_mode X seg
    (in64BitMode_of_flatCode64 h.2.1 h.1.machine.lma)) ?_
  refine svCreate seg ea w128 ?_
  refine UniS.bindk _ (fun X h => svLinear h.1.machine h.2.1 (lg o seg ea 128) s0
    (by show (0 : Int) < ((128 / 8 : Nat) : Int); decide)) ?_
  refine UniS.bindk () (fun X h => checkWritePermission_run_of_mode X seg
    (in64BitMode_of_flatCode64 h.2.1 h.1.machine.lma)) ?_
  refine UniS.bindk o415 (fun X _ => liftM_run_of_ok h415 X) ?_
  refine svCreate seg o415 w8 ?_
  refine UniS.bindk _ (fun X h => svLinear h.1.machine h.2.1 (lg _ seg o415 8) s1
    (by show (0 : Int) < ((8 / 8 : Nat) : Int); decide)) ?_
  refine UniS.bindk q (fun X _ => liftM_run_of_ok hq X) ?_
  refine UniS.bindk false (fun X h => h.1.machine.align) ?_
  refine UniS.getIte (fun X _ => by
    simp only [HAnd.hAnd,AndOp.and,strictAnd,Bool.and_false,Bool.false_and]) ?_
  refine UniS.ite _ (fun _ => ?_) (fun _ => ?_)
  · refine UniS.bindk true (fun X _ => svPriority env wide _ _ X) ?_
    refine UniS.ite _ (fun _ => ?_) (fun hb => absurd rfl hb)
    refine UniS.bindu (svPaging tabs _ hu0 c0 (n := 16) n0 (by decide) (by decide)) fun _ => ?_
    refine UniS.bindu (svPaging tabs _ hu1 c1 (n := 1) n1 (by decide) (by decide)) fun _ => ?_
    refine UniS.ite _ (fun _ => ?_) (fun _ => ?_)
    · refine UniS.bindk _ (fun X _ => rfl) ?_
      exact UniS.failb UserAccess.ss UserAccess.ssFault (fun X _ => rfl)
    · refine UniS.bindk _ (fun X _ => rfl) ?_
      exact UniS.failb UserAccess.gp UserAccess.gpFault (fun X _ => rfl)
  · first
      | exact UniS.keep _ ⟨hu0,c0,n0,hu1,c1,n1⟩ (fun X _ => rfl)
      | (refine UniS.ite _ (fun h => absurd h (by decide)) (fun _ => ?_)
         exact UniS.keep _ ⟨hu0,c0,n0,hu1,c1,n1⟩ (fun X _ => rfl))

omit inst in
def Planned (v : Address_Translation × Address_Translation × BitVec 48 × BitVec 392 ×
    BitVec 2 × BitVec 216) : Prop :=
  Ends (v.1,v.2.1) ∧ v.2.2 = (FxState.Save.reserved,0,3,FxState.Save.order)

theorem svPlan (env : FxState.Save.Canonical inst Uart.Bus) (tabs : UserAccess.Tables m i)
    (wide : Bool) {seg : Segment} {ea : Addr} {asz : Int} (hasz : asz = 32 ∨ asz = 64)
    (segOK : ∀ q, ∃ p, UserAccess.SegmentOK seg q p) (o : X86.Runtime.Oracle) :
    UniS m i o Planned (Emulate_FXSAVE_Write_Plan wide seg ea asz) := by
  have hc : (asz == 16 || asz == 32 || asz == 64) = true := by
    rcases hasz with h | h <;> rw [h] <;> rfl
  unfold Emulate_FXSAVE_Write_Plan
  refine UniS.bindk () (fun X _ => by rw [assert_of_true hc]; try rfl) ?_
  refine UniS.bindk true (fun X h => in64BitMode_of_flatCode64 h.2.1 h.1.machine.lma) ?_
  refine UniS.bindk () (fun X _ => rfl) ?_
  refine UniS.bind (svInit env tabs wide hasz segOK o) fun v o1 hv => ?_
  obtain ⟨first,last⟩ := v
  refine UniS.bindk FxState.Save.reserved (fun X _ => svReserved env wide _ X) ?_
  refine UniS.bindk (0 : BitVec 392) (fun X _ => rfl) ?_
  refine UniS.bindk (0 : BitVec 392) (fun X _ => ?_) ?_
  · refine (specM_forIn_run _ _ (fun i (p : BitVec 392) => Runtime.assignSlice p (i*49) 49 0)
      X _ ?_).trans ?_
    · intro i _ p
      exact (specM_bind_run _ _ (svSlot env wide _ _ X)).trans rfl
    · rw [svPadding]
  refine UniS.bindk (1#1) (fun X h => ?_) ?_
  · change (Except.ok (X.CR4.extractLsb' 9 1),X) = _
    rw [h.1.machine.cr4]
    rfl
  refine UniS.ite _ (fun _ => ?_) (fun hb => absurd (by decide) hb)
  refine UniS.bindk 3 (fun X _ => rfl) ?_
  refine UniS.bindk FxState.Save.order (fun X _ => svOrder env wide _ _ asz hasz X) ?_
  exact UniS.keep _ ⟨hv,rfl⟩ (fun X _ => rfl)

end Kernel.Proofs.Direct.UserInstr.FxMove
