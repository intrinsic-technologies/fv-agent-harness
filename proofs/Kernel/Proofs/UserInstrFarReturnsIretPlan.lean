import Kernel.Proofs.UserInstrFarReturnsIretExit
import Kernel.Proofs.InterruptBufferOrder

namespace Kernel.Proofs.Direct.UserInstr.Iret
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Statement
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {t : BusCpu}

def Test (t : BusCpu) (p : Walk.Action Bool) : Prop :=
  ∃ val, p.run t = (.ok val,t)

theorem test_bind {p : Walk.Action Bool} {k : Bool → Walk.Action Bool}
    (hp : Test t p) (hk : ∀ b, Test t (k b)) : Test t (p >>= k) := by
  obtain ⟨b,hb⟩ := hp
  obtain ⟨v,hv⟩ := hk b
  exact ⟨v,(specM_bind_run _ _ hb).trans hv⟩

theorem test_and {p q : Walk.Action Bool} (hp : Test t p) (hq : Test t q) :
    Test t (do if (← p) then q else pure false) := by
  apply test_bind hp
  intro b
  cases b
  · exact ⟨false,rfl⟩
  · exact hq

theorem test_ite (c : Prop) [Decidable c] {p q : Walk.Action Bool} (hp : Test t p)
    (hq : Test t q) : Test t (if c then p else q) := by
  split <;> assumption

variable [inst : Bindings] {i : Fin 16}

theorem ordered {s : BusCpu} (d : DecoderState inst i s) : InterruptBuffer.Ordered inst := by
  obtain ⟨e,a,env,rfl⟩ := d.platform
  exact InterruptBuffer.ordered env a.tsc

theorem eligible (hw : UserState.Hardware inst i t) (stack : t.SS.is_stack = some true)
    (a : Addr) {w slots : Int} (width : w = 16 ∨ w = 32 ∨ w = 64)
    (count : slots = 2 ∨ slots = 3) :
    Test t (Emulate_Stack_Return_Order_Eligible t.SS a w slots) := by
  obtain ⟨lam,hlam⟩ := hw.machine.env.features t CPUID_LAM_Encoding
  obtain ⟨lass,hlass⟩ := hw.machine.env.features t CPUID_LASS_Encoding
  have rl : CPUID_LAM.run t = (.ok lam,t) := readCPUIDFeature_run hlam
  have rs : CPUID_LASS.run t = (.ok lass,t) := readCPUIDFeature_run hlass
  have init : (Is_64Bit_Code_Segment t.CS).run t = (.ok true,t) := hw.flat.1 t hw.machine.lma
  rcases width with rfl | rfl | rfl <;> rcases count with rfl | rfl
  all_goals
    unfold Emulate_Stack_Return_Order_Eligible
    simp only [beq_self_eq_true,Bool.or_true,Bool.true_or,assert_of_true,pure_bind,stack,
      Int.reduceBEq]
    apply test_bind
    · repeat apply test_and
      all_goals first
        | exact ⟨_,rfl⟩
        | exact ⟨_,(specM_bind_run _ _ rl).trans rfl⟩
        | exact ⟨_,(specM_bind_run _ _ rs).trans rfl⟩
        | exact ⟨true,init⟩
    · intro b
      cases b
      · exact ⟨_,rfl⟩
      · repeat' first
          | exact ⟨_,liftM_run_of_ok (UserAccess.position _) t⟩
          | refine test_ite _ ?_ ?_
          | refine test_bind ?_ (fun _ => ?_)
          | exact ⟨_,rfl⟩

theorem header_plan (o : InterruptBuffer.Ordered inst) (hw : UserState.Hardware inst i t)
    (stack : t.SS.is_stack = some true) (a : Addr) {w : Int}
    (width : w = 16 ∨ w = 32 ∨ w = 64) :
    ∃ o2 o3 : Addr, (Emulate_Buffered_Stack_Return_Header_Plan w t.SS a).run t =
      (.ok (false,⟨.Return_RIP,w,a⟩,⟨.Return_CS,16,o2⟩,⟨.Return_Flags,w,o3⟩),t) := by
  obtain ⟨el,test⟩ := eligible hw stack a width (.inr rfl)
  unfold InterruptBuffer.Ordered at o
  rcases width with rfl | rfl | rfl
  all_goals
    apply Exists.intro
    apply Exists.intro
    unfold Emulate_Buffered_Stack_Return_Header_Plan
    rw [o]
    simp only [beq_self_eq_true,Bool.or_true,Bool.true_or,assert_of_true,pure_bind,
      Int.reduceBEq]
    iterate 5 spec_bind_rfl
    spec_bind_with test
    cases el <;> rfl

theorem pair_plan (o : InterruptBuffer.Ordered inst) (hw : UserState.Hardware inst i t)
    (stack : t.SS.is_stack = some true) (a : Addr) {w : Int}
    (width : w = 16 ∨ w = 32 ∨ w = 64) :
    (Emulate_Buffered_Stack_Return_Pair_Plan .IRET_Stack w t.SS a).run t = (.ok false,t) := by
  obtain ⟨el,test⟩ := eligible hw stack a width (.inl rfl)
  unfold InterruptBuffer.Ordered at o
  rcases width with rfl | rfl | rfl
  all_goals
    unfold Emulate_Buffered_Stack_Return_Pair_Plan
    rw [o]
    simp only [beq_self_eq_true,Bool.or_true,Bool.true_or,assert_of_true,pure_bind,
      Int.reduceBEq]
    spec_bind_with test
    cases el <;> rfl

end Kernel.Proofs.Direct.UserInstr.Iret
