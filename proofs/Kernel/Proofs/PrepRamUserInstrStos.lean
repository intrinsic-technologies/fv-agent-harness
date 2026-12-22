import Kernel.Proofs.PrepRamUserInstrWrites

namespace Kernel.Proofs.Direct.UserInstr.Strings
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec UserAccess
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000
set_option pp.maxSteps 450

variable {i : Fin 16} {s : BusCpu} {a : Int} {n : Nat}

def advanceDI (a : Int) (n : Nat) : Walk.Action Unit := do
  let k ← Std.Integer.Positive_Divide n 8
  directed k (addDI a)

theorem advanceDI_run (s : BusCpu) (ha : AddressSize a) (n : Nat) :
    (advanceDI a n).run s = (.ok (),stepDI s a (delta s.RFLAGS n)) := by
  unfold advanceDI
  rw [specM_bind_run _ _ (divide n s),directed_run s n]
  exact addDI_run s ha _

variable [inst : Bindings]

theorem storeHead (mode : In64BitMode s) (ha : AddressSize a) (w : Size n)
    (c : Instruction_Context) :
    (Instructions.Operations.STORE_STRING a n c).run s =
      (Logical_Mem_Write (size := n) (nullDataSegment s.ES) (offset a (rdi.read s))
        ((Operand.reg 0 : Operand n).read s) .Normal_Alignment false false
        .Memory_Type_Unknown false >>= fun _ => advanceDI a n).run s := by
  unfold Instructions.Operations.STORE_STRING
  simp only [assert_of_true ha.valid,assert_of_true w.valid,pure_bind]
  refine (specM_bind_run _ _ (rax_run s)).trans ?_
  have hn : (n : Int) ≤ 64 := by unfold Size at w; omega
  rw [bitSliceGet_zero (N := (n : Int)) (by omega) hn]
  refine (specM_bind_run _ _ mode).trans ?_
  simp only [↓reduceIte]
  rw [specM_bind_run _ _ (get_run s)]
  refine (specM_bind_run _ _ rfl).trans ?_
  refine (specM_bind_run _ _ (rdi_run s)).trans ?_
  refine (specM_bind_run _ _ (extend_run s ha _)).trans ?_
  rfl

theorem stos (h : UserState.Hardware inst i s) (holes : Holes s.external.ram)
    (backed : UserRun.SlotBacked s.external.ram i) (es : Role s.ES false)
    (ha : AddressSize a) (w : Size n) (c : Instruction_Context) :
    Iteration i s (Instructions.Operations.STORE_STRING a n c) := by
  have mode (z : BusCpu) (v : Prefix.Variant i s z) : In64BitMode z :=
    in64BitMode_of_flatCode64 (variantHardware h v).flat (variantHardware h v).machine.lma
  rcases UserAccess.write h holes backed (es_segment s es (offset a (rdi.read s))) w.width
    ((Operand.reg 0 : Operand n).read s) .Normal_Alignment false false .Memory_Type_Unknown false
    with ⟨e,err,bad⟩ | ⟨ops,conf,good⟩
  · refine ⟨.error e,record (afterFetches s 1) [] [],⟨?_,.refl _,fun _ hx => (List.not_mem_nil hx).elim⟩,?_⟩
    · rintro _ he
      cases he
      exact err
    intro z v
    rw [storeHead (mode z v) ha w]
    have run := bad z v
    obtain ⟨_,_,_,_,rfl⟩ := v
    exact specM_bind_run_error _ _ run
  · refine ⟨.ok (),(stored s ops).index 7 a (delta s.RFLAGS n),
      ⟨(fun _ he => nomatch he),.refl _,conf⟩,?_⟩
    intro z v
    rw [storeHead (mode z v) ha w]
    have run := good z v
    have post := stored_apply v ops
    obtain ⟨_,_,_,_,rfl⟩ := v
    refine (specM_bind_run _ _ run).trans ?_
    rw [advanceDI_run _ ha n,← post,flags_apply,di_apply]
    rfl

end Kernel.Proofs.Direct.UserInstr.Strings
