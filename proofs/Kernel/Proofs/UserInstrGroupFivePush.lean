import Kernel.Proofs.UserAccessPushSized

namespace Kernel.Proofs.Direct.UserAccess
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.maxSteps 420

variable {i : Fin 16} {s z : BusCpu} {n stride : Nat}

noncomputable def codeLinear (s : BusCpu) (a : Addr) (n : Nat) : Address_Translation :=
  { (linearAddressFromOracle s.oracle s.DS s.CPL a).1 with num_bytes := (n/8 : Nat) }

private theorem codeCreate (s : BusCpu) (a : Addr) (size : StackSize n)
    (lma : s.IA32_EFER.LMA = 1) :
    (Create_Linear_Address a n).run s = (.ok (codeLinear s a n),skipBits s 336) := by
  unfold skipBits
  rw [← linearAddressFromOracle_oracle s.oracle s.DS s.CPL a]
  unfold Create_Linear_Address
  have hn := size.width.bounds
  rw [stdPositiveRemainder_eq_pure (by omega : 0 ≤ (n : Int)) (by decide),
      show (n : Int) % 8 = 0 by omega]
  simp only [beq_self_eq_true,assert_of_true,pure_bind]
  spec_bind_with (divide n s)
  spec_run [MonadState.get => get_run _]
  dsimp only
  rw [lma]
  spec_run [MonadState.get => get_run _, Create_Translation => createTranslation_run _ _ _]

private theorem codeDecrement (old : Addr) (stride : Nat) :
    Std.Bits.Subtract_int (n := 64) old (↑(stride/8 : Nat)) =
      .ok (old - BitVec.ofNat 64 (stride/8)) := by
  rw [stdSubtractInt_eq_ok _ _ (by decide),BitVec.ofInt_natCast]
  rfl

noncomputable def codeRequest (s : BusCpu) (code : Segment) (a : Addr) (n : Nat) (check : Bool) :
    Address_Translation :=
  let l := codeLinear s a n
  { l with
    segment := if check then {s.SS with is_stack := some true} else l.segment
    translation_cpl := Runtime.Unsigned (Segment_Selector.RPL code.selector) }

variable [inst : Bindings]

private theorem codeCanonical (h : UserState.Hardware inst i s) (a : Addr) (size : StackSize n) :
    (Is_Canonical_Wrt_Paging_Mode a n false).run s = (.ok (endpoints a (n/8)),s) := by
  have hn := size.width.bounds
  have can := canonical h.machine a (n/8) hn.1 false
  rw [show (↑(n/8 : Nat) : Int) * 8 = n by omega] at can
  exact can

private theorem codeMiss (h : UserState.Hardware inst i s) {code : Segment} (flat : FlatCode64 code) (stack : s.SS.is_stack = some true)
    (old : Addr) (v : BitVec n) (size : StackSize n) (step : StackSize stride) (check : Bool)
    (bad : endpoints (old - BitVec.ofNat 64 (stride/8)) (n/8) = false) :
    (Push_Stack s.SS old code n stride v check).run s = (.error (stackFault s),s) := by
  have can := codeCanonical h (old - BitVec.ofNat 64 (stride/8)) size
  rw [bad] at can
  unfold Push_Stack
  simp only [show (0 : Int) ≤ n by omega,decide_true,size.valid,step.valid,
    assert_of_true,pure_bind,stack]
  spec_run_until [MonadState.get => get_run _, Is_64Bit_Code_Segment => flat.is64Bit _ h.machine.lma,
    Std.Integer.Positive_Divide => divide _ _, Std.Bits.Subtract_int => codeDecrement old stride,
    Is_Canonical_Wrt_Paging_Mode => can]

noncomputable def codeTail (l : Address_Translation) (a : Addr) (v : BitVec n) :
    Walk.Action Addr := do
  let p ← Translate_Linear_To_Physical.interpreted l .Memory_Write
  Physical_Mem_Write p n v
  return a

private theorem codeReady (h : UserState.Hardware inst i s) {code : Segment} (flat : FlatCode64 code) (stack : s.SS.is_stack = some true)
    (old : Addr) (v : BitVec n) (size : StackSize n) (step : StackSize stride) (check : Bool)
    (ok : endpoints (old - BitVec.ofNat 64 (stride/8)) (n/8) = true) :
    let a := old - BitVec.ofNat 64 (stride/8)
    (Push_Stack s.SS old code n stride v check).run s =
      (codeTail (codeRequest s code a n check) a v).run (skipBits s 336) := by
  intro a
  have can := codeCanonical h a size
  rw [show endpoints a (n/8) = true from ok] at can
  have ht : Walk.Machine inst (skipBits s 336) := h.machine.transfer rfl
  have mode : In64BitMode (skipBits s 336) := in64BitMode_of_flatCode64 h.flat ht.lma
  unfold Push_Stack
  simp only [show (0 : Int) ≤ n by omega,decide_true,size.valid,step.valid,
    assert_of_true,pure_bind,stack]
  cases check <;>
    spec_run_until [MonadState.get => get_run _, Is_64Bit_Code_Segment => flat.is64Bit _ h.machine.lma,
      Std.Integer.Positive_Divide => divide _ _, Std.Bits.Subtract_int => codeDecrement old stride,
      Is_Canonical_Wrt_Paging_Mode => can, Create_Linear_Address => codeCreate s a size h.machine.lma,
      Is_Alignment_Checking_Enabled => ht.align, Check_LASS_Violation => ht.lass _,
      Check_Write_Permission => checkWritePermission_run_of_mode _ _ mode,
      Check_Data_Write_Breakpoint => checkDataWriteBreakpoint_run _ _ _ ⟨h.debug⟩] <;>
    rfl

private theorem codeAttempt (h : UserState.Hardware inst i s) (v : UserInstr.Prefix.Variant i s z) :
    Attempt inst s.external.ram i (skipBits z 336) := by
  obtain ⟨_,_,_,ha,rfl⟩ := v
  exact ⟨h.machine.transfer rfl,h.root,readFrame (s := s) ha⟩

theorem pushCode (h : UserState.Hardware inst i s) (holes : Holes s.external.ram)
    (backed : UserRun.SlotBacked s.external.ram i) (stack : s.SS.is_stack = some true)
    {code : Segment} (flat : FlatCode64 code) (cs : code.selector = 0x2b) (old : Addr) (v : BitVec n)
    (size : StackSize n) (step : StackSize stride) (check : Bool) :
    (∃ e bits, DataFault e ∧ ∀ z, UserInstr.Prefix.Variant i s z →
      (Push_Stack s.SS old code n stride v check).run z = (.error e,skipBits z bits)) ∨
    (∃ ops, Confined i ops ∧ ∀ z, UserInstr.Prefix.Variant i s z →
      (Push_Stack s.SS old code n stride v check).run z =
        (.ok (old - BitVec.ofNat 64 (stride/8)),afterPush z ops)) := by
  let a := old - BitVec.ofNat 64 (stride/8)
  cases can : endpoints a (n/8)
  · refine .inl ⟨stackFault s,0,stackFault_data s,?_⟩
    intro z hz
    have hw := variantHardware h hz
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rw [skipBits,oracleSkip_zero]
    exact codeMiss hw flat stack old v size step check can
  let l := codeRequest s code a n check
  have cpl : l.translation_cpl = 3 := by
    change Runtime.Unsigned (Segment_Selector.RPL code.selector) = 3
    rw [cs]; rfl
  have user : User l := by
    refine ⟨?_,rfl⟩
    unfold Is_User_Mode_Access
    rw [cpl]
    rfl
  have init (z : BusCpu) (hz : UserInstr.Prefix.Variant i s z) :
      (Push_Stack s.SS old code n stride v check).run z = (codeTail l a v).run (skipBits z 336) := by
    have hw := variantHardware h hz
    obtain ⟨_,_,_,_,rfl⟩ := hz
    exact codeReady hw flat stack old v size step check can
  have tabs : Tables s.external.ram i := ⟨h.focus.tree,h.focus.boot,h.focus.devices,holes,backed⟩
  have hn := size.width.bounds
  rcases tabs.access (n := n/8) user .Memory_Write rfl hn.1 hn.2.1 cpl with
      ⟨addr,reason,fail⟩ | ⟨p,span,_,run⟩
  · refine .inl ⟨_,336,pfFault addr .Memory_Write reason,?_⟩
    intro z hz
    rw [init z hz]
    exact specM_bind_run_error _ _ (fail _ (codeAttempt h hz))
  · refine .inr ⟨_,span.confined v,?_⟩
    intro z hz
    have hw := codeAttempt h hz
    rw [init z hz]
    unfold codeTail
    spec_bind_with (run _ hw)
    spec_bind_with (span.write hn.2.2 backed hw v)
    rfl

end Kernel.Proofs.Direct.UserAccess
