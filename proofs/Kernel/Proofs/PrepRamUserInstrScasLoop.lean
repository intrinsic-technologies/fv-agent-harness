import Kernel.Proofs.PrepRamUserInstrCmpsRep

namespace Kernel.Proofs.Direct.UserInstr.Strings
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec UserAccess
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000
set_option pp.maxSteps 450

variable {a : Int} {z : BusCpu} {d : Change} {act : Walk.Action Unit}

def hit (want : BitVec 1) (d : Change) : Bool := Runtime.BitSlice.get d.flags 6 1 == want

def scanAgain (a : Int) (want : BitVec 1) (d : Change) : Bool :=
  remaining a d.regs[gprIndex 1] and hit want d

def scanPost (a : Int) (want : BitVec 1) (old : Addr) : Prefix.PM Unit := do
  Runtime.liftTotal (Repeat_String_Operation.assign
    (not (← Std.Bits.Is_Zero (size := a) (← (do
      Runtime.assert (a ≤ 64)
      Runtime.assert (0 ≤ a)
      pure (Runtime.BitSlice.get (← Runtime.liftTotal RCX) 0 a))))
      and (← Runtime.liftTotal RFLAGS.ZF) == want))
  if (← get).Repeat_String_Operation then
    modify ({ · with RFLAGS := old })

theorem partialZero (ha : AddressSize a) (s : BusCpu) (x : Runtime.Bits a) :
    (liftM (Std.Bits.Is_Zero (size := a) x) : Prefix.PM Bool).run s =
      some (.ok (x == 0),s) := by
  rcases ha with rfl|rfl <;> rfl

theorem partialSub (ha : AddressSize a) (s : BusCpu) (x : Runtime.Bits a) :
    (liftM (Std.Bits.Subtract_int (n := a) x 1) : Prefix.PM (Runtime.Bits a)).run s =
      some (.ok (x - 1),s) := by
  rcases ha with rfl|rfl <;> rfl

theorem writeDown (ha : AddressSize a) (d : Change) (z : BusCpu) :
    (Write_RCX (size := a) (Runtime.BitSlice.get (rcx.read (d.apply z)) 0 a - 1)).run
      (d.apply z) = (.ok (),(d.downCX a).apply z) := by
  have h := downCX_apply ha d z
  unfold decrement at h
  rw [specM_bind_run _ _ (rcx_run _),specM_bind_run _ _ (subOne _ ha _)] at h
  exact h

theorem scanPost_run (ha : AddressSize a) (want : BitVec 1) (old : Addr) (d : Change) (z : BusCpu) :
    (scanPost a want old).run (d.apply z) =
      some (.ok (),(d.resume old (scanAgain a want d)).apply z) := by
  unfold scanPost
  simp only [assert_of_true ha.le,assert_of_true ha.ge,pure_bind,bind_assoc]
  rw [partialSpecM_liftTotal_bind_run _ _ (rcx_run _),
    partialSpecM_bind_run _ _ (partialZero ha _ _)]
  refine (partialSpecM_liftTotal_bind_run _ _ (show (RFLAGS.ZF : Walk.Action (BitVec 1)).run
    (d.apply z) = (.ok (Runtime.BitSlice.get d.flags 6 1),d.apply z) from rfl)).trans ?_
  unfold rcx
  rw [Operand.read_reg64]
  refine (partialSpecM_liftTotal_bind_run _ _ (show
    (Repeat_String_Operation.assign (scanAgain a want d)).run (d.apply z) =
      (.ok (),{d.apply z with Repeat_String_Operation := scanAgain a want d}) from rfl)).trans ?_
  rw [partialSpecM_get_bind_run]
  cases scanAgain a want d <;> rfl

variable [inst : Bindings]

open scoped X86.Runtime.PartialSyntax in
noncomputable def scanLoop (a : Int) (width : Nat) (want : BitVec 1)
    (act : Walk.Action Unit) (old : Addr) : Prefix.PM Unit := do
  let n : Int := Runtime.Unsigned (← (do
    Runtime.assert (a ≤ 64)
    Runtime.assert (0 ≤ a)
    pure (Runtime.BitSlice.get (← Runtime.liftTotal RCX) 0 a)))
  if (n == 0) then
    modify ({ · with Repeat_String_Operation := false })
  else
    let mut k : Int ← Runtime.liftTotal (Get_Repeat_String_Stride width n)
    while decide (k > 0) do
      Runtime.liftTotal act
      Runtime.liftTotal (Write_RCX (size := a) (← Std.Bits.Subtract_int (n := a) (← (do
        Runtime.assert (a ≤ 64)
        Runtime.assert (0 ≤ a)
        pure (Runtime.BitSlice.get (← Runtime.liftTotal RCX) 0 a))) 1))
      Runtime.liftTotal (Repeat_String_Operation.assign ((← Runtime.liftTotal RFLAGS.ZF) == want))
      k := k - 1
      if not (← get).Repeat_String_Operation then
        k := 0
  scanPost a want old

theorem scanLoop_empty (ha : AddressSize a) (width : Nat) (want : BitVec 1)
    (act : Walk.Action Unit) (old : Addr) (d : Change) (z : BusCpu)
    (empty : (count a (rcx.read (d.apply z)) == 0) = true) :
    (scanLoop a width want act old).run (d.apply z) =
      some (.ok (),(d.clear.resume old (scanAgain a want d.clear)).apply z) := by
  unfold scanLoop
  unfold count at empty
  simp only [assert_of_true ha.le,assert_of_true ha.ge,pure_bind,bind_assoc]
  rw [partialSpecM_liftTotal_bind_run _ _ (rcx_run _),empty,ite_eq_left rfl,
    partialSpecM_modify_bind_run]
  exact scanPost_run ha want old d.clear z

theorem scanLoop_ok (hs : Prelude.UnitStringStride inst) (ha : AddressSize a)
    (width : Nat) (want : BitVec 1) (old : Addr)
    (nz : (count a (rcx.read z) == 0) = false) (ok : act.run z = (.ok (),d.apply z)) :
    (scanLoop a width want act old).run z = some (.ok (),
      ((d.downCX a).resume old (scanAgain a want (d.downCX a))).apply z) := by
  have pos := count_pos nz
  unfold count at nz pos
  unfold scanLoop
  simp only [assert_of_true ha.le,assert_of_true ha.ge,pure_bind,bind_assoc]
  rw [partialSpecM_liftTotal_bind_run _ _ (rcx_run z),nz,ite_eq_right Bool.false_ne_true,
    partialSpecM_liftTotal_bind_run _ _ (getRepeatStringStride_run hs z _ _ pos),
    partialSpecM_forIn_eq]
  let mid := {d.downCX a with again := hit want d}
  refine (partialSpecM_bind_run _ _ (partialSpecM_loop_yield_run _ 0 0 _
    (u := mid.apply z) (t := mid.apply z) ?b1 ?b2)).trans ?after
  case b1 =>
    simp only [show decide ((1 : Int) > 0) = true from rfl,↓reduceIte]
    rw [partialSpecM_liftTotal_bind_run _ _ ok,
      partialSpecM_liftTotal_bind_run _ _ (rcx_run _),
      partialSpecM_bind_run _ _ (partialSub ha _ _),
      partialSpecM_liftTotal_bind_run _ _ (writeDown ha d z)]
    refine (partialSpecM_liftTotal_bind_run _ _ rfl).trans ?_
    refine (partialSpecM_liftTotal_bind_run _ _ rfl).trans ?_
    rw [partialSpecM_get_bind_run]
    split <;> rfl
  case b2 =>
    apply partialSpecM_loop_done_run
    simp only [show decide ((0 : Int) > 0) = false from rfl,Bool.false_eq_true,↓reduceIte]
    rfl
  case after => exact scanPost_run ha want old mid z

theorem scanLoop_error (hs : Prelude.UnitStringStride inst) (ha : AddressSize a)
    (width : Nat) (want : BitVec 1) (old : Addr) {e : UserAccess.Fault} {t : BusCpu}
    (nz : (count a (rcx.read z) == 0) = false) (err : act.run z = (.error e,t)) :
    (scanLoop a width want act old).run z = some (.error e,t) := by
  have pos := count_pos nz
  unfold count at nz pos
  unfold scanLoop
  simp only [assert_of_true ha.le,assert_of_true ha.ge,pure_bind,bind_assoc]
  rw [partialSpecM_liftTotal_bind_run _ _ (rcx_run z),nz,ite_eq_right Bool.false_ne_true,
    partialSpecM_liftTotal_bind_run _ _ (getRepeatStringStride_run hs z _ _ pos),
    partialSpecM_forIn_eq]
  apply partialSpecM_bind_run_error
  rw [Runtime.PartialLoop.forIn]
  apply partialSpecM_bind_run_error
  simp only [show decide ((1 : Int) > 0) = true from rfl,↓reduceIte]
  exact partialSpecM_bind_run_error (Runtime.liftTotal act) _ (congrArg some err)

end Kernel.Proofs.Direct.UserInstr.Strings
