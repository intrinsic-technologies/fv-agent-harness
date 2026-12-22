import Kernel.Proofs.UserInstrGroupFiveFar
import Kernel.Proofs.UserInstrGroupFivePush
import Kernel.Proofs.UserAccessEnterEffects

namespace Kernel.Proofs.Direct.UserInstr.GroupFive
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Statement
open scoped X86.Machine.Hardware X86.Runtime.Syntax
open Branch
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.maxSteps 500
set_option pp.structureInstances false

def newCode (u : Segment_Selector) : Segment :=
  {codeAt u with selector := Segment_Selector.setRPL (codeAt u).selector (Runtime.BitSlice.get (3 : Int) 0 2)}

theorem newCode_eq {u : Segment_Selector} (ok : UserSelector u) : newCode u = RunNmi.ucs :=
  assignedUser ok

def farSel : (w : Nat) → BitVec 16 → BitVec w
  | 16, x => x
  | w, x => BitVec.ofNat w x.toNat

def farIP : (w : Nat) → Addr → BitVec w
  | 64, x => x
  | w, x => (Runtime.BitSlice.get x 0 (w : Int) : BitVec w)

def callDone (t : BusCpu) (ss : Segment) (dest sp : Addr) : BusCpu :=
  (Operand.reg 4 : Operand 64).write {farJumped t dest with SS := ss} sp

def callResult (r1 : Result Addr) (t1 : BusCpu) (r2 : Result Addr) (t2 : BusCpu)
    (rc : Result Unit) (ss : Segment) (dest : Addr) : Result Unit × BusCpu :=
  match r1 with
  | .error e => (.error e,t1)
  | .ok _ =>
    match r2 with
    | .error e => (.error e,t2)
    | .ok a =>
      match rc with
      | .error e => (.error e,t2)
      | .ok () => (.ok (),callDone t2 ss dest a)

variable [inst : Bindings] {s t t1 t2 : BusCpu} {i : Fin 16} {sel u : Segment_Selector} {w : Nat}

omit inst in
theorem updateStack_run (x : BusCpu) (ss : Segment) (sp : Addr)
    (stack : ss.is_stack = some true) (mode : In64BitMode {x with SS := ss}) :
    (Update_Stack_Pointer ss sp : Prefix.SM Unit).run x =
      (.ok (),(Operand.reg 4 : Operand 64).write {x with SS := ss} sp) := by
  unfold Update_Stack_Pointer
  simp only [stack]
  spec_run [MonadState.get => get_run _,
    Stack_Address_Size => stackAddressSize_run_of_stack _ _ stack mode,
    RSP_write => rspWrite_run _ _]

theorem callAccepted (hw : UserState.Hardware inst i s) (ht : UserState.Hardware inst i t)
    (width : w = 16 ∨ w = 32 ∨ w = 64) (off : BitVec w) (ok : UserSelector u)
    (load : (Load_Segment_Descriptor sel s.CS false).run s = (.ok (codeAt u),t))
    {r1 : Result Addr}
    (push1 : (Push_Stack t.SS (stackPtr s) (newCode u) w w (farSel w t.CS.selector) false).run t =
      (r1,t1))
    {r2 : Result Addr}
    (push2 : ∀ a, r1 = .ok a →
      (Push_Stack t.SS a (newCode u) w w (farIP w t1.Next_IP) false).run t1 = (r2,t2))
    {rc : Result Unit}
    (check : ∀ a, r2 = .ok a → (Check_New_RIP (newCode u) (off.setWidth 64)).run t2 = (rc,t2))
    (h2 : ∀ a, r2 = .ok a → UserState.Hardware inst i t2) (stack : t.SS.is_stack = some true) :
    (farOp true w off sel).run s = callResult r1 t1 r2 t2 rc t.SS (off.setWidth 64) := by
  change (X86.Instructions.Operations.CALL_FAR w off sel).run s = _
  rcases width with rfl | rfl | rfl
  all_goals
    unfold X86.Instructions.Operations.CALL_FAR
    spec_bind_with (width_check s (by decide))
    spec_bind_with (Selector.mode hw)
    spec_bind_with (rsp_run s)
    spec_bind_with (get_run s)
    spec_bind_with load
    spec_bind_with (wide_offset t off (by decide))
    spec_run_until [MonadState.get => Selector.user_get ht.cpl,
      Is_Task_Segment => ordinary_code (codeAt_kind u),
      Get_Segment_Type => codeAt_kind u,
      Segment_Descriptor.DPL.partial => codeAt_privilege t u,
      Code_Segment_Checks => codeAt_checks ht u,
      Segment_Descriptor.A.partial => codeAt_accessed t u,
      Is_Non_Conforming_Code_Segment => codeAt_nonconforming u]
    erw [Selector.rpl_le u]
    spec_run_until [MonadState.get => Selector.user_get ht.cpl,
      Is_Task_Segment => ordinary_code (codeAt_kind u),
      Get_Segment_Type => codeAt_kind u,
      Segment_Descriptor.DPL.partial => codeAt_privilege t u,
      Code_Segment_Checks => codeAt_checks ht u,
      Segment_Descriptor.A.partial => codeAt_accessed t u,
      Is_Non_Conforming_Code_Segment => codeAt_nonconforming u]
    cases r1 with
    | error e => exact specM_bind_run_error _ _ push1
    | ok a =>
      spec_bind_with push1
      spec_run_until [MonadState.get => get_run _]
      cases r2 with
      | error e => exact specM_bind_run_error _ _ (push2 a rfl)
      | ok b =>
        spec_bind_with (push2 a rfl)
        have h2 := h2 b rfl
        have limits : 0 ≤ t2.CPL ∧ t2.CPL ≤ 3 := by rw [h2.cpl]; decide
        have cet : Prelude.CR4.ControlFlowEnforcementDisabled t2.CR4 := by
          rw [h2.machine.cr4]; exact ⟨rfl⟩
        have endbr : t2.CR4.extractLsb' 23 1 = 0 := by rw [h2.machine.cr4]; rfl
        have bf : (Branch_Far (newCode u) (off.setWidth 64)).run t2 =
            (.ok (),farJumped t2 (off.setWidth 64)) := by
          rw [newCode_eq ok]
          exact branchFar h2.machine h2.cpl _
        have upd := updateStack_run (farJumped t2 (off.setWidth 64)) t.SS b stack
          (in64BitMode_of_flatCode64 RunNmi.ucs_flat h2.machine.lma)
        cases rc with
        | error e => exact specM_bind_run_error _ _ (check b rfl)
        | ok x =>
          cases x
          spec_bind_with (check b rfl)
          spec_run [MonadState.get => get_run _,
            CET.Is_Shadow_Stack_Enabled => isShadowStackEnabled_run_of_cet t2 limits cet,
            Is_End_Branch_Enabled => isEndBranchEnabled_run_of_cet t2 limits endbr,
            Branch_Far => bf,
            Update_Stack_Pointer => upd]

section Replay
open UserAccess

def twice (b : Before) (ops1 ops2 : Stores) : MemEffect :=
  UserAccess.Enter.compose (b.pushed ops1) ⟨oracleSkip (oracleSkip b.oracle 336) 336,["store"],ops2⟩

def secondFault (b : Before) (ops1 : Stores) (bits : Nat) : MemEffect :=
  ⟨oracleSkip (oracleSkip b.oracle 336) bits,"store" :: b.events,ops1⟩

variable {z : BusCpu} {c : Instruction_Context} {ip : Addr} {n j k : Nat} {keep : Bool}
  {mr : BitVec 8}

omit inst in
theorem secondCpu (b : Before) (v : Prefix.Variant i s z) (ops1 : Stores) (bits : Nat) :
    skipBits (afterPush (b.start z) ops1) bits = (b.stay s).apply ((secondFault b ops1 bits).apply z) := by
  rw [b.stackCpu v ops1]
  rfl

omit inst in
theorem twiceCpu (b : Before) (v : Prefix.Variant i s z) (ops1 ops2 : Stores) :
    afterPush (afterPush (b.start z) ops1) ops2 = (b.stay s).apply ((twice b ops1 ops2).apply z) := by
  rw [b.stackCpu v ops1,twice,← UserAccess.Enter.apply_compose]
  rfl

omit inst in
theorem twiceDone (b : Before) (v : Prefix.Variant i s z) (ops1 ops2 : Stores) (dest sp : Addr) :
    callDone (afterPush (afterPush (b.start z) ops1) ops2) (b.start z).SS dest sp =
      reloadCS ((b.success s dest sp).apply ((twice b ops1 ops2).apply z)) := by
  rw [twiceCpu b v ops1 ops2]
  simp only [callDone,Before.success,Operand.write_reg64]
  rfl

omit inst in
theorem newCode_flat {u : Segment_Selector} (ok : UserSelector u) : FlatCode64 (newCode u) := by
  rw [newCode_eq ok]
  exact RunNmi.ucs_flat

omit inst in
theorem newCode_selector {u : Segment_Selector} (ok : UserSelector u) :
    (newCode u).selector = 0x2b := by
  rw [newCode_eq ok]
  rfl

theorem callAt {b t : Before} (v : Prefix.Variant i s z)
    (hw : UserState.Hardware inst i (b.start z)) (ht : UserState.Hardware inst i (t.start z))
    (width : w = 16 ∨ w = 32 ∨ w = 64) (off : BitVec w) (ok : UserSelector u)
    (load : (Load_Segment_Descriptor sel (b.start z).CS false).run (b.start z) =
      (.ok (codeAt u),t.start z))
    {r1 : Result Addr}
    (push1 : (Push_Stack (t.start s).SS (stackPtr s) (newCode u) w w
      (farSel w (t.start s).CS.selector) false).run (t.start z) = (r1,t1))
    {r2 : Result Addr}
    (push2 : ∀ a, r1 = .ok a →
      (Push_Stack (t.start s).SS a (newCode u) w w (farIP w t1.Next_IP) false).run t1 = (r2,t2))
    {rc : Result Unit}
    (check : ∀ a, r2 = .ok a → (Check_New_RIP (newCode u) (off.setWidth 64)).run t2 = (rc,t2))
    (h2 : ∀ a, r2 = .ok a → UserState.Hardware inst i t2) (stack : (t.start s).SS.is_stack = some true) :
    (farOp true w off sel).run (b.start z) =
      callResult r1 t1 r2 t2 rc (t.start z).SS (off.setWidth 64) := by
  have ss : (t.start z).SS = (t.start s).SS := by obtain ⟨_,_,_,_,rfl⟩ := v; rfl
  have cs : (t.start z).CS = (t.start s).CS := by obtain ⟨_,_,_,_,rfl⟩ := v; rfl
  have sp : stackPtr (b.start z) = stackPtr s := by
    have gr : (b.start z).GPR = s.GPR := v.gpr 0
    unfold stackPtr
    rw [gr]
  refine callAccepted hw ht width off ok load ?_ ?_ check h2 ?_
  · rw [ss,cs,sp]
    exact push1
  · rw [ss]
    exact push2
  · rw [ss,stack]

theorem farCallRM (op : Opcode i s false c ip 0xff n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff)
    (byte : ModRM i s ip j k mr) (md : mr.extractLsb' 6 2 ≠ 3)
    (sel : mr.extractLsb' 3 3 = 3) : PathReplay i s := by
  refine farPointer op d extra byte md true sel ?_
  intro b size off ptr width run
  refine farChecked op d gap b true off ptr width run ?_
  intro t u ok load
  have hw (z) (v : Prefix.Variant i s z) := variantHardware (b.access d).hardware (b.variant v)
  have ht (z) (v : Prefix.Variant i s z) := variantHardware (t.access d).hardware (t.variant v)
  have size' : StackSize size := width
  have stack : (t.start s).SS.is_stack = some true := d.ready.fields.stack
  have a0 := t.access d
  apply FullReplay.path
  rcases pushCode a0.hardware a0.holes a0.backed stack (newCode_flat ok) (newCode_selector ok)
      (stackPtr s) (farSel size (t.start s).CS.selector) size' size' false with
    ⟨e,bits,err,fail⟩ | ⟨ops1,conf1,push1⟩
  · refine op.memoryFault d (t.stay s) (.refl _) (t.fault bits) (fun _ h => by cases h) err ?_
    intro z v
    have hz := hw z v
    have tz := ht z v
    have lz := load z v
    have pz := fail _ (t.variant v)
    have miss := t.missed v bits
    refine (run z v).trans (congrArg some ?_)
    exact (callAt (r2 := .error e) (t2 := s) (rc := .ok ()) v hz tz width off ok lz
      pz (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) stack).trans
      (congrArg (Prod.mk _) miss)
  have a1 := a0.push conf1
  let old2 := stackPtr s - BitVec.ofNat 64 (size/8)
  rcases pushCode a1.hardware a1.holes a1.backed stack (newCode_flat ok) (newCode_selector ok)
      old2 (farIP size (afterPush (t.start s) ops1).Next_IP) size' size' false with
    ⟨e,bits,err,fail⟩ | ⟨ops2,conf2,push2⟩
  · refine op.memoryFault d (t.stay s) (.refl _) (secondFault t ops1 bits)
      (fun x h => conf1 x h) err ?_
    intro z v
    have hz := hw z v
    have tz := ht z v
    have lz := load z v
    have pz := push1 _ (t.variant v)
    have qz := fail _ (variantPush (t.variant v) conf1)
    have miss := secondCpu t v ops1 bits
    refine (run z v).trans (congrArg some ?_)
    exact (callAt (rc := .ok ()) v hz tz width off ok lz pz
      (fun _ h => by cases h; exact qz) (fun _ h => by cases h) (fun _ h => by cases h) stack).trans
      (congrArg (Prod.mk _) miss)
  have conf : Confined i (twice t ops1 ops2).stores := by
    intro x hx
    rcases List.mem_append.mp (show x ∈ ops1 ++ ops2 from hx) with h|h
    · exact conf1 x h
    · exact conf2 x h
  have a2 := a1.push conf2
  cases can : canonical48 (off.setWidth 64) with
  | false =>
    refine op.memoryFault d (t.stay s) (.refl _) (twice t ops1 ops2) conf gpFault ?_
    intro z v
    have hz := hw z v
    have tz := ht z v
    have lz := load z v
    have pz := push1 _ (t.variant v)
    have v1 := variantPush (t.variant v) conf1
    have qz := push2 _ v1
    have h2 := variantHardware a2.hardware (variantPush v1 conf2)
    have cz := check_target h2.machine (newCode_flat ok) (off.setWidth 64)
    rw [can] at cz
    have miss := twiceCpu t v ops1 ops2
    refine (run z v).trans (congrArg some ?_)
    exact (callAt v hz tz width off ok lz pz (fun _ h => by cases h; exact qz)
      (fun _ _ => cz) (fun _ _ => h2) stack).trans (congrArg (Prod.mk _) miss)
  | true =>
    have target : Canonical (off.setWidth 64) := by unfold Canonical; rw [position,can]
    refine reloadFar op d extra (t.success s (off.setWidth 64) (old2 - BitVec.ofNat 64 (size/8)))
      (.refl _) (twice t ops1 ops2) conf rfl target ?_
    intro z v
    have hz := hw z v
    have tz := ht z v
    have lz := load z v
    have pz := push1 _ (t.variant v)
    have v1 := variantPush (t.variant v) conf1
    have qz := push2 _ v1
    have h2 := variantHardware a2.hardware (variantPush v1 conf2)
    have cz := check_target h2.machine (newCode_flat ok) (off.setWidth 64)
    rw [can] at cz
    have done := twiceDone t v ops1 ops2 (off.setWidth 64) (old2 - BitVec.ofNat 64 (size/8))
    refine (run z v).trans (congrArg some ?_)
    exact (callAt v hz tz width off ok lz pz (fun _ h => by cases h; exact qz)
      (fun _ _ => cz) (fun _ _ => h2) stack).trans (congrArg (Prod.mk _) done)

end Replay

end Kernel.Proofs.Direct.UserInstr.GroupFive
