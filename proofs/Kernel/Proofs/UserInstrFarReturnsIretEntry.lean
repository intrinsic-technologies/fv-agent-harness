import Kernel.Proofs.UserInstrFarReturnsIretHeader

namespace Kernel.Proofs.Direct.UserInstr.Iret
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Statement
open scoped X86.Machine.Hardware X86.Runtime.Syntax
open Branch GroupFive UserAccess
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false
set_option linter.unusedSimpArgs false

def entry (t : BusCpu) (a : Addr) (lock : Bool) (act : Prefix.SM Unit) : Result Unit × BusCpu :=
  if lock then (.error Prefix.ud,t) else act.run {t with Next_IP := a}

variable [inst : Bindings] {i : Fin 16} {s z t t' : BusCpu} {c : Instruction_Context}
  {ip : Addr} {n j : Nat} {keep : Bool}

theorem decodeCF (op : Opcode i s false c ip 0xcf n j keep) (d : DecoderState inst i s) :
    ∃ w : Nat, (w = 16 ∨ w = 32 ∨ w = 64) ∧ ∀ z, Prefix.Variant i s z →
      (decoder false ip c).run (afterFetches z n) =
        some (entry (afterFetches z j) (BitVec.add ip 1#64) c.lock_prefix_present
          (Instructions.Operations.IRET (w : Int))) := by
  have bit : c.rex_w = 0 ∨ c.rex_w = 1 := (show ∀ b : BitVec 1, b = 0 ∨ b = 1 by decide) _
  rcases bit with rex | rex
  · cases osz : c.osz_prefix_present with
    | false =>
      refine ⟨32,.inr (.inl rfl),fun z v => ?_⟩
      have m := d.mode.after v j
      have feat := features d.hardware.machine.env (afterFetches z j)
      have sel : Select_Legacy_0_Opcode_CF c true 0 = .ok 1 := by
        unfold Select_Legacy_0_Opcode_CF
        rw [osz,rex]
        rfl
      refine (FarReturns.dispatchCF op d z v).trans (congrArg some ?_)
      unfold Decode_Legacy_0_Opcode_CF
      decoder_select (afterFetches z j) m feat [] sel
      simp only [Int.reduceBEq,↓reduceIte]
      refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _
        (s := afterFetches z j) rfl).trans ?_
      refine (specM_bind_pure_unit_run _ _).trans ?_
      unfold Instructions.IRETD_2 entry
      rw [rex,osz]
      cases c.lock_prefix_present <;> rfl
    | true =>
      refine ⟨16,.inl rfl,fun z v => ?_⟩
      have m := d.mode.after v j
      have feat := features d.hardware.machine.env (afterFetches z j)
      have sel : Select_Legacy_0_Opcode_CF c true 0 = .ok 3 := by
        unfold Select_Legacy_0_Opcode_CF
        rw [osz,rex]
        rfl
      refine (FarReturns.dispatchCF op d z v).trans (congrArg some ?_)
      unfold Decode_Legacy_0_Opcode_CF
      decoder_select (afterFetches z j) m feat [] sel
      simp only [Int.reduceBEq,↓reduceIte]
      refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _
        (s := afterFetches z j) rfl).trans ?_
      refine (specM_bind_pure_unit_run _ _).trans ?_
      unfold Instructions.IRET_2 entry
      rw [rex]
      cases c.lock_prefix_present <;> rfl
  · refine ⟨64,.inr (.inr rfl),fun z v => ?_⟩
    have m := d.mode.after v j
    have feat := features d.hardware.machine.env (afterFetches z j)
    have sel : Select_Legacy_0_Opcode_CF c true 0 = .ok 2 := by
      unfold Select_Legacy_0_Opcode_CF
      rw [rex]
      cases c.osz_prefix_present <;> rfl
    refine (FarReturns.dispatchCF op d z v).trans (congrArg some ?_)
    unfold Decode_Legacy_0_Opcode_CF
    decoder_select (afterFetches z j) m feat [] sel
    simp only [Int.reduceBEq,↓reduceIte]
    refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _
      (s := afterFetches z j) rfl).trans ?_
    refine (specM_bind_pure_unit_run _ _).trans ?_
    unfold Instructions.IRETQ entry
    rw [rex]
    cases c.lock_prefix_present <;> rfl

omit inst in
theorem ntRun (t : BusCpu) :
    (RFLAGS.NT : Walk.Action (BitVec 1)).run (unblock t) =
      (.ok (t.RFLAGS.extractLsb' 14 1),unblock t) := rfl

set_option hygiene false in
local macro "iret_prelude" : tactic =>
  `(tactic| (
    unfold Instructions.Operations.IRET
    spec_bind_rfl
    spec_bind_with (liftM_run_of_ok (show Serialize_Instructions = .ok () from rfl) t)
    spec_bind_with (Selector.mode hw)
    spec_bind_rfl
    spec_bind_rfl
    spec_bind_with (get_run t)
    spec_bind_with (show (get : Walk.Action BusCpu).run t =
      (.ok {t with VMX_Operation_Mode := .Outside_VMX_Operation},t) by rw [← vm]; rfl)
    spec_bind_with (show (Event_Blocked.setNMI_BLOCKED false : Walk.Action Unit).run t =
      (.ok (),unblock t) from rfl)
    spec_bind_with nr))

variable {w : Int}

theorem preludeNT (hw : UserState.Hardware inst i t)
    (vm : t.VMX_Operation_Mode = .Outside_VMX_Operation) (width : w = 16 ∨ w = 32 ∨ w = 64)
    (nt : t.RFLAGS.extractLsb' 14 1 = 1) :
    (Instructions.Operations.IRET w).run t = (.error (Selector.fault 0),unblock t) := by
  have nr := ntRun t
  rw [nt] at nr
  rcases width with rfl | rfl | rfl
  all_goals
    iret_prelude
    rfl

theorem preludeFault (hw : UserState.Hardware inst i t)
    (vm : t.VMX_Operation_Mode = .Outside_VMX_Operation) (width : w = 16 ∨ w = 32 ∨ w = 64)
    (nt : t.RFLAGS.extractLsb' 14 1 = 0) {e : Prefix.Error}
    (hdr : (Iret_Pop_RIP_CS_Flags w).run (unblock t) = (.error e,t')) :
    (Instructions.Operations.IRET w).run t = (.error e,t') := by
  have nr := ntRun t
  rw [nt] at nr
  rcases width with rfl | rfl | rfl
  all_goals
    iret_prelude
    exact specM_bind_run_error _ _ hdr

theorem preludeRead (hw : UserState.Hardware inst i t)
    (vm : t.VMX_Operation_Mode = .Outside_VMX_Operation) (width : w = 16 ∨ w = 32 ∨ w = 64)
    (nt : t.RFLAGS.extractLsb' 14 1 = 0) (h' : Walk.Machine inst t')
    {rip : Addr} {sel : BitVec 16} {flags rsp : Addr}
    (hdr : (Iret_Pop_RIP_CS_Flags w).run (unblock t) = (.ok (rip,sel,flags,rsp),t')) :
    (Instructions.Operations.IRET w).run t =
      (Iret_Protected_Or_IA32e_Mode w sel rip flags rsp).run t' := by
  have priv : (Segment_Selector.RPL.partial (Runtime.InitializedBits.ofValue sel) :
      Walk.Action (BitVec 2)).run t' = (.ok (Segment_Selector.RPL sel),t') := by
    simp only [Segment_Selector.RPL.partial,readSlice_ofValue]
    rfl
  have nr := ntRun t
  rw [nt] at nr
  rcases width with rfl | rfl | rfl
  all_goals
    iret_prelude
    spec_bind_with hdr
    spec_bind_with (UserFault.fred h')
    spec_bind_with priv
    spec_bind_rfl
    spec_bind_rfl
    rfl

end Kernel.Proofs.Direct.UserInstr.Iret
