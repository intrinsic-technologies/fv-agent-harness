import Kernel.Proofs.UserStepBusStore
import Kernel.Proofs.UserStepBusMovLoadBus
import Kernel.Proofs.UserAccessStackOp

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

variable {i : Fin 16} {s : BusCpu} {n stride : Nat}

private theorem createStack (s : BusCpu) (a : Addr) (size : UserAccess.StackSize n)
    (lma : s.IA32_EFER.LMA = 1) :
    (Create_Linear_Address a n).run s =
      (.ok (UserAccess.stackLinear s a n),UserAccess.skipBits s 336) := by
  unfold UserAccess.skipBits
  rw [← linearAddressFromOracle_oracle s.oracle s.DS s.CPL a]
  unfold Create_Linear_Address
  have hn := size.width.bounds
  rw [stdPositiveRemainder_eq_pure (by omega : 0 ≤ (n : Int)) (by decide),
      show (n : Int) % 8 = 0 by omega]
  simp only [beq_self_eq_true,assert_of_true,pure_bind]
  spec_bind_with (UserAccess.divide n s)
  spec_run [MonadState.get => get_run _]
  dsimp only
  rw [lma]
  spec_run [MonadState.get => get_run _, Create_Translation => createTranslation_run _ _ _]

private theorem decrement (old : Addr) (stride : Nat) :
    Std.Bits.Subtract_int (n := 64) old (↑(stride/8 : Nat)) =
      .ok (old - BitVec.ofNat 64 (stride/8)) := by
  rw [stdSubtractInt_eq_ok _ _ (by decide),BitVec.ofInt_natCast]
  rfl

variable [inst : Bindings]

private theorem stackCanonical (h : UserState.Hardware inst i s) (a : Addr)
    (size : UserAccess.StackSize n) :
    (Is_Canonical_Wrt_Paging_Mode a n false).run s = (.ok (UserAccess.endpoints a (n/8)),s) := by
  have hn := size.width.bounds
  have can := UserAccess.canonical h.machine a (n/8) hn.1 false
  rw [show (↑(n/8 : Nat) : Int) * 8 = n by omega] at can
  exact can

private theorem stackReady (h : UserState.Hardware inst i s) (stack : s.SS.is_stack = some true)
    (old : Addr) (v : BitVec n) (size : UserAccess.StackSize n)
    (step : UserAccess.StackSize stride) (check : Bool)
    (ok : UserAccess.endpoints (old - BitVec.ofNat 64 (stride/8)) (n/8) = true) :
    let a := old - BitVec.ofNat 64 (stride/8)
    (Push_Stack s.SS old s.CS n stride v check).run s =
      (UserAccess.stackTail (UserAccess.stackRequest s a n check) a v).run
        (UserAccess.skipBits s 336) := by
  intro a
  have can := stackCanonical h a size
  rw [show UserAccess.endpoints a (n/8) = true from ok] at can
  have ht : Walk.Machine inst (UserAccess.skipBits s 336) := h.machine.transfer rfl
  have mode : In64BitMode (UserAccess.skipBits s 336) := in64BitMode_of_flatCode64 h.flat ht.lma
  unfold Push_Stack
  simp only [show (0 : Int) ≤ n by omega,decide_true,size.valid,step.valid,
    assert_of_true,pure_bind,stack]
  cases check <;>
    spec_run_until [MonadState.get => get_run _,
      Is_64Bit_Code_Segment => h.flat.is64Bit _ h.machine.lma,
      Std.Integer.Positive_Divide => UserAccess.divide _ _,
      Std.Bits.Subtract_int => decrement old stride,
      Is_Canonical_Wrt_Paging_Mode => can, Create_Linear_Address => createStack s a size h.machine.lma,
      Is_Alignment_Checking_Enabled => ht.align, Check_LASS_Violation => ht.lass _,
      Check_Write_Permission => checkWritePermission_run_of_mode _ _ mode,
      Check_Data_Write_Breakpoint => checkDataWriteBreakpoint_run _ _ _ ⟨h.debug⟩] <;>
    rfl

variable {live : JobChannel.Startup.Window.Present}

theorem pushStack (h : UserState.Hardware inst i s) (win : Window live i s.external.ram)
    (backed : UserRun.SlotBacked s.external.ram i) (stack : s.SS.is_stack = some true)
    (cs : s.CS.selector = 0x2b) (old : Addr) (v : BitVec 64) {A : AddressSpace}
    (mapped : ∀ j < 8, IsMapped live ((old - BitVec.ofNat 64 8).toNat + j))
    (cov : ∀ j < 8, A.vaToPa (old - BitVec.ofNat 64 8 + BitVec.ofNat 64 j) =
      some (slotByte i ((old - BitVec.ofNat 64 8).toNat + j))) :
    ∃ ph, (Push_Stack s.SS old s.CS ((64 : Nat) : Int) ((64 : Nat) : Int) v false).run s =
        (.ok (old - BitVec.ofNat 64 8),UserAccess.afterPush s (UserAccess.writes ph v)) ∧
      UserAccess.Span i ph 8 ∧ Covers A ph (old - BitVec.ofNat 64 8) 8 := by
  have size : UserAccess.StackSize 64 := .inr (.inr rfl)
  have m7 := mapped 7 (by decide)
  have hi : (old - BitVec.ofNat 64 8).toNat + 8 ≤ 2^47 := by
    have h7 : (old - BitVec.ofNat 64 8).toNat + 7 < 2^32 + 2^26 := m7.2.1
    omega
  have ep : UserAccess.endpoints (old - BitVec.ofNat 64 (64/8)) (64/8) = true :=
    endpoints_low hi (by decide)
  rw [stackReady h stack old v size size false ep]
  let l := UserAccess.stackRequest s (old - BitVec.ofNat 64 8) 64 false
  have cpl : l.translation_cpl = 3 := by
    change Runtime.Unsigned (Segment_Selector.RPL s.CS.selector) = 3
    rw [cs]; rfl
  have user : UserAccess.User l := by
    refine ⟨?_,rfl⟩
    unfold Is_User_Mode_Access
    rw [cpl]
    rfl
  have h1 : UserState.Hardware inst i (UserAccess.skipBits s 336) :=
    h.transfer rfl (Frame.refl _)
  have w : UserAccess.Width 64 := .inr (.inr (.inr (.inl rfl)))
  obtain ⟨ph,tr,span,_,cov'⟩ := translated h1 win l user .Memory_Write w rfl cpl mapped cov
  have hw : UserAccess.Attempt inst s.external.ram i (UserAccess.skipBits s 336) :=
    ⟨h1.machine,h1.root,Frame.refl _⟩
  refine ⟨ph,?_,span,cov'⟩
  unfold UserAccess.stackTail
  spec_bind_with tr
  spec_bind_with (span.write (n := 64) (by decide) backed hw v)
  rfl

theorem pushOperation (h : UserState.Hardware inst i s) (win : Window live i s.external.ram)
    (backed : UserRun.SlotBacked s.external.ram i) (stack : s.SS.is_stack = some true)
    (cs : s.CS.selector = 0x2b) (v : BitVec 64) {A : AddressSpace}
    (mapped : ∀ j < 8, IsMapped live ((stackPtr s - BitVec.ofNat 64 8).toNat + j))
    (cov : ∀ j < 8, A.vaToPa (stackPtr s - BitVec.ofNat 64 8 + BitVec.ofNat 64 j) =
      some (slotByte i ((stackPtr s - BitVec.ofNat 64 8).toNat + j))) :
    ∃ ph, (Instructions.Operations.PUSH 64 v).run s =
        (.ok (),{UserAccess.afterPush s (UserAccess.writes ph v) with
          GPR := UserAccess.pushRegs s 64}) ∧
      UserAccess.Span i ph 8 ∧ Covers A ph (stackPtr s - BitVec.ofNat 64 8) 8 := by
  obtain ⟨ph,ok,span,cov'⟩ := pushStack h win backed stack cs (stackPtr s) v mapped cov
  refine ⟨ph,?_,span,cov'⟩
  unfold Instructions.Operations.PUSH
  spec_run [MonadState.get => get_run _,RSP => rsp_run _,Push_Stack => ok,
    RSP_write => rspWrite_run _ _]

end Kernel.Proofs.Direct.UserStepBus
