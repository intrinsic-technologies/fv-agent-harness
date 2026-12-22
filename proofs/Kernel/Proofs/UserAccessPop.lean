import Kernel.Proofs.UserAccessRead

namespace Kernel.Proofs.Direct.UserAccess
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def StackSize (n : Nat) : Prop := n = 16 ∨ n = 32 ∨ n = 64

variable {n stride : Nat}

theorem StackSize.valid (width : StackSize n) :
    ((n : Int) == 16 || (n : Int) == 32 || (n : Int) == 64) = true := by
  rcases width with rfl|rfl|rfl <;> decide

theorem StackSize.width (width : StackSize n) : Width n := by
  unfold Width
  unfold StackSize at width
  omega

variable [inst : Bindings] {s z : BusCpu} {i : Fin 16}

private theorem popRun (h : UserState.Hardware inst i z) (stack : s.SS.is_stack = some true)
    (old : Addr) (size : StackSize n) (step : StackSize stride)
    {r : Except Fault (BitVec n)} {t : BusCpu}
    (rd : (Logical_Mem_Read (nullDataSegment s.SS) old n .Memory_Read .Normal_Alignment false).run z =
      (r,t)) : (Pop_Stack s.SS old n stride).run z =
        (r.map (fun v => (v,old + BitVec.ofNat 64 (stride/8))),t) := by
  have mode := in64BitMode_of_flatCode64 h.flat h.machine.lma
  unfold Pop_Stack
  simp only [show (0 : Int) ≤ n by omega,decide_true,size.valid,step.valid,
    assert_of_true,pure_bind,stack]
  refine (specM_bind_run _ _ (s := z) (t := z) (value := true) rfl).trans ?_
  refine (specM_bind_run _ _ (s := z) (t := z) (value := ()) rfl).trans ?_
  spec_bind_with (stackAddressSize_run_of_stack z _ stack mode)
  spec_bind_with (divide stride z)
  spec_bind_with mode
  refine (specM_bind_run (liftM (Null_Segment s.SS)) _ (s := z) (t := z)
    (value := nullDataSegment s.SS) rfl).trans ?_
  spec_bind_with (requireSliceLow_full_run z old)
  spec_bind_with (zeroExtend_full_run z old)
  cases r with
  | error e => exact specM_bind_run_error _ _ rd
  | ok v =>
    have add : (Std.Bits.Add_int (n := 64) old (↑(stride/8 : Nat))) =
        .ok (old + BitVec.ofNat 64 (stride/8)) := by
      rw [stdAddInt_eq_ok _ _ (by decide),BitVec.ofInt_natCast]
      rfl
    spec_bind_with rd
    spec_bind_with (liftM_run_of_ok add t)
    simp only [show ((64 : Int) == 16) = false from rfl,Bool.false_eq_true,↓reduceIte]
    spec_bind_with (requireSliceLow_full_run _ _)
    exact (specM_bind_run _ _ (zeroExtend_full_run _ _)).trans rfl

theorem pop (h : UserState.Hardware inst i s) (holes : Holes s.external.ram)
    (backed : UserRun.SlotBacked s.external.ram i) (stack : s.SS.is_stack = some true)
    (code : s.SS.is_code.isSome) (data : s.SS.is_64bit_mode_data_segment.isSome)
    (old : Addr) (size : StackSize n) (step : StackSize stride) :
    (∃ e, DataFault e ∧ ∀ z, UserInstr.Prefix.Variant i s z →
      (Pop_Stack s.SS old n stride).run z = (.error e,afterFetches z 1)) ∨
    (∃ v : BitVec n, ∀ z, UserInstr.Prefix.Variant i s z →
      (Pop_Stack s.SS old n stride).run z =
        (.ok (v,old + BitVec.ofNat 64 (stride/8)),dataAccess z "load")) := by
  have hs := nullSegment s.SS code data (by rw [stack]; rfl) old
  rcases read h holes backed hs size.width .Normal_Alignment .Memory_Read (.inl rfl)
      false (by simp) (by simp) with ⟨e,f,fail⟩ | ⟨v,rd⟩
  · exact .inl ⟨e,f,fun z hz => popRun (variantHardware h hz) stack old size step (fail z hz)⟩
  · exact .inr ⟨v,fun z hz => popRun (variantHardware h hz) stack old size step (rd z hz)⟩

theorem pop64 (h : UserState.Hardware inst i s) (holes : Holes s.external.ram)
    (backed : UserRun.SlotBacked s.external.ram i) (stack : s.SS.is_stack = some true)
    (code : s.SS.is_code.isSome) (data : s.SS.is_64bit_mode_data_segment.isSome)
    (old : Addr) :
    (∃ e, DataFault e ∧ ∀ z, UserInstr.Prefix.Variant i s z →
      (Pop_Stack s.SS old 64 64).run z = (.error e,afterFetches z 1)) ∨
    (∃ v : Addr, ∀ z, UserInstr.Prefix.Variant i s z →
      (Pop_Stack s.SS old 64 64).run z = (.ok (v,old+8#64),dataAccess z "load")) :=
  pop h holes backed stack code data old (n := 64) (stride := 64) (by unfold StackSize; decide) (by unfold StackSize; decide)

end Kernel.Proofs.Direct.UserAccess
