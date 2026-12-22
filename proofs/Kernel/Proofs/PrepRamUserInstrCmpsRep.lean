import Kernel.Proofs.PrepRamUserInstrTransfer

namespace Kernel.Proofs.Direct.UserInstr.Strings
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec UserAccess
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000
set_option pp.maxSteps 450

variable {i : Fin 16} {s z : BusCpu} {a : Int} {act : Walk.Action Unit}
  {d : Change} {r : Result Unit}

def Change.resume (d : Change) (old : Addr) (go : Bool) : Change :=
  {d with again := go, flags := if go then old else d.flags}

theorem Sound.resume (h : Sound i s r d) (go : Bool) : Sound i s r (d.resume s.RFLAGS go) := by
  refine ⟨h.allowed,?_,h.stores⟩
  cases go
  · exact h.flags
  · exact .refl _

def repeatCompare (a : Int) (eq : Bool) (d : Change) : Bool :=
  remaining a d.regs[gprIndex 1] and ((Runtime.BitSlice.get d.flags 6 1 == 1#1) == eq)

def compareCheck (a : Int) (eq : Bool) (old : Addr) : Walk.Action Unit := do
  let go := not (← Std.Bits.Is_Zero (size := a) (Runtime.BitSlice.get (← RCX) 0 a))
    and ((← RFLAGS.ZF) == 1#1) == eq
  modify ({ · with Repeat_String_Operation := go })
  if go then
    modify ({ · with RFLAGS := old })

theorem compareCheck_run (ha : AddressSize a) (eq : Bool) (old : Addr) (d : Change) (z : BusCpu) :
    (compareCheck a eq old).run (d.apply z) =
      (.ok (),(d.resume old (repeatCompare a eq d)).apply z) := by
  unfold compareCheck
  rw [specM_bind_run _ _ (rcx_run _),specM_bind_run _ _ (zero _ ha _)]
  refine (specM_bind_run _ _ (show (RFLAGS.ZF : Walk.Action (BitVec 1)).run (d.apply z) =
    (.ok (Runtime.BitSlice.get d.flags 6 1),d.apply z) from rfl)).trans ?_
  unfold rcx
  rw [Operand.read_reg64]
  change (do
    modify (fun t : BusCpu => {t with Repeat_String_Operation := repeatCompare a eq d})
    if repeatCompare a eq d then modify ({ · with RFLAGS := old }) : Walk.Action Unit).run
      (d.apply z) = _
  cases repeatCompare a eq d <;> rfl

def comparePass (a : Int) (repeated eq : Bool) (act : Walk.Action Unit) : Walk.Action Unit := do
  let old := (← get).RFLAGS
  act
  if repeated then
    decrement a
    compareCheck a eq old

theorem comparePass_step (ha : AddressSize a) (repeated eq : Bool) (it : Iteration i s act) :
    Iteration i s (comparePass a repeated eq act) := by
  obtain ⟨r,d,h,step⟩ := it
  cases r with
  | error e =>
    refine ⟨.error e,d,h,?_⟩
    intro z v
    unfold comparePass
    rw [specM_bind_run _ _ (get_run z)]
    exact specM_bind_run_error _ _ (step z v)
  | ok _ =>
    cases repeated with
    | false =>
      refine ⟨.ok (),d,h,?_⟩
      intro z v
      unfold comparePass
      rw [specM_bind_run _ _ (get_run z),specM_bind_run _ _ (step z v)]
      rfl
    | true =>
      have downOk : Sound i s (.ok ()) (d.downCX a) := ⟨h.allowed,h.flags,h.stores⟩
      refine ⟨.ok (),_,downOk.resume (repeatCompare a eq (d.downCX a)),?_⟩
      intro z v
      have old : z.RFLAGS = s.RFLAGS := by obtain ⟨_,_,_,_,rfl⟩ := v; rfl
      unfold comparePass
      rw [specM_bind_run _ _ (get_run z),specM_bind_run _ _ (step z v),ite_eq_left rfl,
        specM_bind_run _ _ (downCX_apply ha d z),old]
      exact compareCheck_run ha eq _ _ _

def compareStart (a : Int) (repeated eq : Bool) (act : Walk.Action Unit) : Walk.Action Unit := do
  if (repeated and (← Std.Bits.Is_Zero (size := a) (Runtime.BitSlice.get (← RCX) 0 a))) then
    return ()
  comparePass a repeated eq act

theorem compareStart_step (ha : AddressSize a) (repeated eq : Bool) (it : Iteration i s act) :
    Iteration i s (compareStart a repeated eq act) := by
  have run (z : BusCpu) (v : Prefix.Variant i s z) :
      (compareStart a repeated eq act).run z =
        (if repeated and (Runtime.BitSlice.get (rcx.read s) 0 a == 0) then
          (pure () : Walk.Action Unit) else comparePass a repeated eq act).run z := by
    unfold compareStart
    rw [specM_bind_run _ _ (rcx_run z),specM_bind_run _ _ (zero _ ha _)]
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl
  by_cases skipCmp : (repeated and (Runtime.BitSlice.get (rcx.read s) 0 a == 0)) = true
  · refine ⟨.ok (),initial s,unchanged s i,?_⟩
    intro z v
    rw [run z v,ite_eq_left skipCmp,initial_apply v]
    rfl
  · obtain ⟨r,d,h,step⟩ := comparePass_step ha repeated eq it
    refine ⟨r,d,h,?_⟩
    intro z v
    rw [run z v,ite_eq_right skipCmp,step z v]

def resetFirst (act : Walk.Action Unit) : Walk.Action Unit := do
  modify ({ · with Repeat_String_Operation := false })
  act

theorem resetFirst_step (it : Iteration i {s with Repeat_String_Operation := false} act) :
    Iteration i s (resetFirst act) := by
  obtain ⟨r,d,h,step⟩ := it
  refine ⟨r,d,⟨h.allowed,h.flags,h.stores⟩,?_⟩
  intro z v
  unfold resetFirst
  refine (specM_bind_run (modify (fun t : BusCpu => {t with Repeat_String_Operation := false}) :
    Walk.Action Unit) _ (s := z) rfl).trans ?_
  have vs : Prefix.Variant i {s with Repeat_String_Operation := false}
      {z with Repeat_String_Operation := false} := by
    obtain ⟨st,m,es,he,rfl⟩ := v
    exact ⟨st,m,es,he,rfl⟩
  exact step _ vs

variable [inst : Bindings] {c : Instruction_Context} {width : Nat}

theorem compareRun (ctx : c.is_mode64 = true) (w : Size width) (s : BusCpu)
    (ip : Addr) (repeated eq : Bool) :
    (Instructions.Compare_String ip c width repeated eq).run s =
      if c.lock_prefix_present then (.error Prefix.ud,s) else
      (resetFirst (compareStart (scanAddressSize c) repeated eq (body c width .compare))).run
        {s with Next_IP := ip} := by
  have ha := addressSize c
  unfold Instructions.Compare_String
  rw [assert_of_true w.valid,pure_bind]
  cases c.lock_prefix_present with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte]
    rw [specM_bind_run (modify (fun t : BusCpu => {t with Next_IP := ip})) _ (s := s) rfl]
    unfold resetFirst
    rw [specM_bind_run (modify (fun t : BusCpu => {t with Repeat_String_Operation := false})) _
      (s := {s with Next_IP := ip}) rfl,specM_bind_run _ _ (addressSize_scan c ctx _)]
    unfold compareStart comparePass decrement compareCheck body
    simp only [assert_of_true ha.le,assert_of_true ha.ge,pure_bind,bind_assoc]
    rfl

theorem compareTransfer {ip : Addr} {x : BitVec 8} {n j : Nat} {keep : Bool}
    (op : Opcode i s false c ip x n j keep) (d : DecoderState inst i s)
    (extra : OrdinaryData s) (w : Size width) (repeated eq : Bool)
    (run : ∀ z, Prefix.Variant i s z → (Decode_Legacy_0 ip c).run (afterFetches z n) =
      some ((Instructions.Compare_String (ip + 1#64) c width repeated eq).run (afterFetches z j))) :
    PathReplay i s := by
  cases lock : c.lock_prefix_present with
  | true =>
    refine (op.ud d.ready ?_).path
    intro z v
    have result := run z v
    rw [compareRun op.legacy.1.1.1 w,lock] at result
    exact result
  | false =>
    have it := body_step d extra op.legacy w .compare j (ip + 1#64) false
    refine liftIteration op d (Canonical.next (k := 1) (op.low d) (by decide)) (k := j)
      (resetFirst_step (compareStart_step (addressSize c) repeated eq it)) ?_
    intro z v
    have result := run z v
    rw [compareRun op.legacy.1.1.1 w,lock] at result
    exact result

end Kernel.Proofs.Direct.UserInstr.Strings
