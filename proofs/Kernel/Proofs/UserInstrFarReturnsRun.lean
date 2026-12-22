import Kernel.Proofs.UserInstrFamilies
import Kernel.Proofs.UserInstrGroupFiveFar

namespace Kernel.Proofs.Direct.UserInstr.FarReturns
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Statement
open scoped X86.Machine.Hardware X86.Runtime.Syntax
open Branch GroupFive
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.maxSteps 500
set_option pp.structureInstances false

def released (rsp : Addr) (src : BitVec 16) : Addr :=
  if src = 0 then rsp else rsp + BitVec.ofNat 64 src.toNat

def returned (t : BusCpu) (rip sp : Addr) : BusCpu :=
  (Operand.reg 4 : Operand 64).write (farJumped t rip) sp

def sameResult (rc : Result Unit) (t : BusCpu) (rip sp : Addr) : Result Unit × BusCpu :=
  match rc with
  | .error e => (.error e,t)
  | .ok () => (.ok (),returned t rip sp)

def grantGp : Prefix.Error := .raised (.Exception_Info ⟨GP_Exception,0,0⟩)

variable {x y y2 y3 : BusCpu} {i : Fin 16} {w : Nat}

theorem release_run (t : BusCpu) (ss : Segment) (rsp : Addr) (src : BitVec 16)
    (stack : ss.is_stack = some true) (mode : In64BitMode t) :
    (Release_Parameters ss rsp src : Prefix.SM Addr).run t = (.ok (released rsp src),t) := by
  unfold Release_Parameters released
  by_cases h : src = 0
  · subst h
    rfl
  · have zero : Std.Bits.Is_Zero (size := 16) src = .ok false := by
      have eq : Std.Bits.Is_Zero (size := 16) src = .ok (src == 0#16) := rfl
      rw [eq]
      exact congrArg Except.ok (beq_eq_false_iff_ne.mpr h)
    simp only [h,↓reduceIte]
    spec_run [Std.Bits.Is_Zero => zero,
      Stack_Address_Size => stackAddressSize_run_of_stack _ _ stack mode]

variable [inst : Bindings]

theorem sameReturn_run (h : UserState.Hardware inst i y) (rip rsp : Addr) {rc : Result Unit}
    (check : (Check_New_RIP (codeAt 0x2b) rip).run y = (rc,y)) :
    (Return_To_Same_Privilege (codeAt 0x2b) rip rsp : Prefix.SM Unit).run y =
      sameResult rc y rip rsp := by
  have limits : 0 ≤ y.CPL ∧ y.CPL ≤ 3 := by rw [h.cpl]; decide
  have cet : Prelude.CR4.ControlFlowEnforcementDisabled y.CR4 := by
    rw [h.machine.cr4]; exact ⟨rfl⟩
  rw [show codeAt 0x2b = RunNmi.ucs from rfl] at check ⊢
  unfold Return_To_Same_Privilege
  cases rc with
  | error e => exact specM_bind_run_error _ _ check
  | ok v =>
    cases v
    spec_bind_with check
    spec_bind_with (get_run y)
    spec_bind_with (isShadowStackEnabled_run_of_cet y limits cet)
    spec_bind_with (branchFar h.machine h.cpl rip)
    exact rspWrite_run _ _

theorem retPop1 (hw : UserState.Hardware inst i x) (width : w = 16 ∨ w = 32 ∨ w = 64)
    (src : BitVec 16) {e : Prefix.Error}
    (fault : (Pop_Stack x.SS (stackPtr x + BitVec.ofNat 64 (w/8)) 16 w).run x = (.error e,y)) :
    (X86.Instructions.Operations.RET_FAR (w : Int) src : Prefix.SM Unit).run x = (.error e,y) := by
  rcases width with rfl | rfl | rfl
  all_goals
    unfold X86.Instructions.Operations.RET_FAR
    spec_bind_with (width_check x (by decide))
    spec_bind_with (Selector.mode hw)
    spec_run_until [MonadState.get => get_run _, RSP => rsp_run _,
      Std.Integer.Positive_Divide => UserAccess.divide _ _]
    exact specM_bind_run_error _ _ fault

theorem retPop2 (hw : UserState.Hardware inst i x) (width : w = 16 ∨ w = 32 ∨ w = 64)
    (src : BitVec 16) {sel : BitVec 16} {r : Addr} {e : Prefix.Error}
    (ok1 : (Pop_Stack x.SS (stackPtr x + BitVec.ofNat 64 (w/8)) 16 w).run x = (.ok (sel,r),y))
    (fault : (Pop_Stack y.SS (stackPtr y) w w).run y = (.error e,y2)) :
    (X86.Instructions.Operations.RET_FAR (w : Int) src : Prefix.SM Unit).run x = (.error e,y2) := by
  rcases width with rfl | rfl | rfl
  all_goals
    unfold X86.Instructions.Operations.RET_FAR
    spec_bind_with (width_check x (by decide))
    spec_bind_with (Selector.mode hw)
    spec_run_until [MonadState.get => get_run _, RSP => rsp_run _,
      Std.Integer.Positive_Divide => UserAccess.divide _ _]
    spec_bind_with ok1
    spec_run_until [MonadState.get => get_run _, RSP => rsp_run _]
    exact specM_bind_run_error _ _ fault

theorem retNull (hw : UserState.Hardware inst i x) (width : w = 16 ∨ w = 32 ∨ w = 64)
    (src : BitVec 16) {sel : BitVec 16} {r : Addr} {rip : BitVec w} {r2 : Addr}
    (ok1 : (Pop_Stack x.SS (stackPtr x + BitVec.ofNat 64 (w/8)) 16 w).run x = (.ok (sel,r),y))
    (ok2 : (Pop_Stack y.SS (stackPtr y) w w).run y = (.ok (rip,r2),y2))
    (null : Is_Null_Segment_Selector sel = .ok true) :
    (X86.Instructions.Operations.RET_FAR (w : Int) src : Prefix.SM Unit).run x =
      (.error grantGp,y2) := by
  rcases width with rfl | rfl | rfl
  all_goals
    unfold X86.Instructions.Operations.RET_FAR
    spec_bind_with (width_check x (by decide))
    spec_bind_with (Selector.mode hw)
    spec_run_until [MonadState.get => get_run _, RSP => rsp_run _,
      Std.Integer.Positive_Divide => UserAccess.divide _ _]
    spec_bind_with ok1
    spec_run_until [MonadState.get => get_run _, RSP => rsp_run _]
    spec_bind_with ok2
    spec_bind_with (liftM_run_of_ok null y2)
    rfl

theorem retLoadFault (hw : UserState.Hardware inst i x) (width : w = 16 ∨ w = 32 ∨ w = 64)
    (src : BitVec 16) {sel : BitVec 16} {r : Addr} {rip : BitVec w} {r2 : Addr}
    {e : Prefix.Error}
    (ok1 : (Pop_Stack x.SS (stackPtr x + BitVec.ofNat 64 (w/8)) 16 w).run x = (.ok (sel,r),y))
    (ok2 : (Pop_Stack y.SS (stackPtr y) w w).run y = (.ok (rip,r2),y2))
    (nn : Is_Null_Segment_Selector sel = .ok false)
    (load : (Load_Segment_Descriptor sel y2.CS false).run y2 = (.error e,y3)) :
    (X86.Instructions.Operations.RET_FAR (w : Int) src : Prefix.SM Unit).run x =
      (.error e,y3) := by
  rcases width with rfl | rfl | rfl
  all_goals
    unfold X86.Instructions.Operations.RET_FAR
    spec_bind_with (width_check x (by decide))
    spec_bind_with (Selector.mode hw)
    spec_run_until [MonadState.get => get_run _, RSP => rsp_run _,
      Std.Integer.Positive_Divide => UserAccess.divide _ _]
    spec_bind_with ok1
    spec_run_until [MonadState.get => get_run _, RSP => rsp_run _]
    spec_bind_with ok2
    spec_bind_with (liftM_run_of_ok nn y2)
    spec_bind_with (get_run y2)
    exact specM_bind_run_error _ _ load

theorem retRejected (hw : UserState.Hardware inst i x) (h3 : UserState.Hardware inst i y3)
    (width : w = 16 ∨ w = 32 ∨ w = 64)
    (src : BitVec 16) {sel : BitVec 16} {r : Addr} {rip : BitVec w} {r2 : Addr} {cs : Segment}
    (ok1 : (Pop_Stack x.SS (stackPtr x + BitVec.ofNat 64 (w/8)) 16 w).run x = (.ok (sel,r),y))
    (ok2 : (Pop_Stack y.SS (stackPtr y) w w).run y = (.ok (rip,r2),y2))
    (nn : Is_Null_Segment_Selector sel = .ok false)
    (load : (Load_Segment_Descriptor sel y2.CS false).run y2 = (.ok cs,y3))
    (same : cs.selector = sel) {rpl : BitVec 2} (hr : Segment_Selector.RPL sel = rpl) {b : Bool}
    (valid : Is_Valid_Code_Segment cs (Runtime.Unsigned rpl) = .ok b)
    (bad : (decide (Runtime.Unsigned rpl < 3) || !b) = true) :
    (X86.Instructions.Operations.RET_FAR (w : Int) src : Prefix.SM Unit).run x =
      (.error (Selector.gp sel),y3) := by
  have valid' : Is_Valid_Code_Segment cs (Runtime.Unsigned (Segment_Selector.RPL cs.selector)) =
      .ok b := by rw [same,hr]; exact valid
  have choices : ∀ v : BitVec 2, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by decide
  rcases choices rpl with rfl | rfl | rfl | rfl <;> cases b <;>
    (try exact absurd bad (by decide))
  all_goals
    rcases width with rfl | rfl | rfl
    all_goals
      unfold X86.Instructions.Operations.RET_FAR
      spec_bind_with (width_check x (by decide))
      spec_bind_with (Selector.mode hw)
      spec_run_until [MonadState.get => get_run _, RSP => rsp_run _,
        Std.Integer.Positive_Divide => UserAccess.divide _ _]
      spec_bind_with ok1
      spec_run_until [MonadState.get => get_run _, RSP => rsp_run _]
      spec_bind_with ok2
      spec_bind_with (liftM_run_of_ok nn y2)
      spec_bind_with (get_run y2)
      spec_bind_with load
      spec_bind_with (UserFault.fred h3.machine)
      spec_bind_with (Selector.user_get h3.cpl)
      spec_bind_with (Selector.user_get h3.cpl)
      spec_bind_with (liftM_run_of_ok valid' y3)
      try simp only [same,hr]
      rfl

theorem retAccepted (hw : UserState.Hardware inst i x) (h3 : UserState.Hardware inst i y3)
    (width : w = 16 ∨ w = 32 ∨ w = 64)
    (src : BitVec 16) {r : Addr} {rip : BitVec w} {r2 : Addr} {dest : Addr} {rc : Result Unit}
    (ok1 : (Pop_Stack x.SS (stackPtr x + BitVec.ofNat 64 (w/8)) 16 w).run x =
      (.ok (0x2b,r),y))
    (ok2 : (Pop_Stack y.SS (stackPtr y) w w).run y = (.ok (rip,r2),y2))
    (load : (Load_Segment_Descriptor 0x2b y2.CS false).run y2 = (.ok (codeAt 0x2b),y3))
    (target : Runtime.assignSlice (0 : BitVec 64) 0 (w : Int) rip = dest)
    (check : (Check_New_RIP (codeAt 0x2b) dest).run y3 = (rc,y3))
    (stack : y3.SS.is_stack = some true) :
    (X86.Instructions.Operations.RET_FAR (w : Int) src : Prefix.SM Unit).run x =
      sameResult rc y3 dest (released r src) := by
  have nn : Is_Null_Segment_Selector (0x2b : BitVec 16) = .ok false := rfl
  have mode := in64BitMode_of_flatCode64 h3.flat h3.machine.lma
  have rel := release_run y3 y3.SS r src stack mode
  have back := sameReturn_run h3 dest (released r src) check
  subst target
  rcases width with rfl | rfl | rfl
  all_goals
    unfold X86.Instructions.Operations.RET_FAR
    spec_bind_with (width_check x (by decide))
    spec_bind_with (Selector.mode hw)
    spec_run_until [MonadState.get => get_run _, RSP => rsp_run _,
      Std.Integer.Positive_Divide => UserAccess.divide _ _]
    spec_bind_with ok1
    spec_run_until [MonadState.get => get_run _, RSP => rsp_run _]
    spec_bind_with ok2
    spec_bind_with (liftM_run_of_ok nn y2)
    spec_bind_with (get_run y2)
    spec_bind_with load
    spec_bind_with (UserFault.fred h3.machine)
    spec_bind_with (Selector.user_get h3.cpl)
    spec_bind_with (Selector.user_get h3.cpl)
    spec_bind_with (liftM_run_of_ok (codeAt_valid 0x2b) y3)
    spec_bind_with (codeAt_checks h3 0x2b)
    spec_bind_with (codeAt_accessed y3 0x2b)
    spec_bind_with (get_run y3)
    spec_bind_with rel
    spec_bind_with (Selector.user_get h3.cpl)
    exact back

end Kernel.Proofs.Direct.UserInstr.FarReturns
