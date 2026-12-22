import Kernel.Proofs.UserStepBusPush
import Kernel.Proofs.UserStepBusLoadCross

namespace Kernel.Proofs.Direct.UserStepBus
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Machine (AddressSpace)
open JobChannel.Startup.Window (IsMapped startVA)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option pp.maxSteps 420
set_option backward.isDefEq.lazyWhnfCore false

variable [inst : Bindings] {s z : BusCpu} {i : Fin 16} {n stride : Nat}

private theorem popRun (h : UserState.Hardware inst i z) (stack : s.SS.is_stack = some true)
    (old : Addr) (size : UserAccess.StackSize n) (step : UserAccess.StackSize stride)
    {r : Except (X86.Runtime.Error X86.Exception) (BitVec n)} {t : BusCpu}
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
  spec_bind_with (UserAccess.divide stride z)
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

variable {live : JobChannel.Startup.Window.Present}

theorem popOperation (h : UserState.Hardware inst i s) (win : Window live i s.external.ram)
    (backed : UserRun.SlotBacked s.external.ram i) (stack : s.SS.is_stack = some true)
    (code : s.SS.is_code.isSome) (data : s.SS.is_64bit_mode_data_segment.isSome)
    {A : AddressSpace}
    (mapped : ∀ j < 8, IsMapped live ((stackPtr s).toNat + j))
    (cov : ∀ j < 8, A.vaToPa (stackPtr s + BitVec.ofNat 64 j) =
      some (slotByte i ((stackPtr s).toNat + j))) :
    (Instructions.Operations.POP 64).run s =
      (.ok (memLoad (Kernel.Spec.Machine.View.mk (a := A) s.external.ram) (stackPtr s) 64,
        stackPtr s + BitVec.ofNat 64 8),dataAccess s "load") := by
  have size : UserAccess.StackSize 64 := .inr (.inr rfl)
  have hs := UserAccess.nullSegment s.SS code data (by rw [stack]; rfl) (stackPtr s)
  have m7 := mapped 7 (by decide)
  have hi : (stackPtr s).toNat + 8 ≤ 2^47 := by
    have h7 : (stackPtr s).toNat + 7 < 2^32 + 2^26 := m7.2.1
    omega
  have lr : UserAccess.linearResult (UserAccess.logical s (nullDataSegment s.SS) (stackPtr s) 64)
      (stackPtr s) .Normal_Alignment =
      .ok (UserAccess.linearize (UserAccess.logical s (nullDataSegment s.SS) (stackPtr s) 64)
        (stackPtr s)) :=
    linear_normal _ _ (k := 8) rfl (endpoints_low hi (by decide))
  have rd := logicalReadAny (A := A) h win backed hs size.width .Normal_Alignment lr mapped cov
  have ok := popRun h stack (stackPtr s) size size rd
  unfold Instructions.Operations.POP
  spec_run [MonadState.get => get_run _,RSP => rsp_run _,Pop_Stack => ok]

end Kernel.Proofs.Direct.UserStepBus
