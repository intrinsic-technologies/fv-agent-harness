import Kernel.Proofs.PrepRamUserInstrPortDecode

namespace Kernel.Proofs.Direct.UserInstr.Strings
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000
set_option pp.structureInstances false
set_option pp.maxSteps 180

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j : Nat} {keep : Bool}

set_option hygiene false in
local macro "port_choice" input:term:max w:num rep:term:max dispatch:ident opcode:ident selectForm:ident
    code:num proof:term:max form:ident : tactic =>
  `(tactic| (
    refine .inr ⟨$w,$rep,by unfold PortWidth; decide,?_⟩
    intro z v
    have m := d.mode.after v j
    have feat := features d.hardware.machine.env (afterFetches z j)
    have sel : $selectForm c true 0 = .ok $code := $proof
    have run : ($opcode ip c).run (afterFetches z j) =
        ($form (BitVec.add ip 1#64) c).run (afterFetches z j) := by
      unfold $opcode
      decoder_select (afterFetches z j) m feat [] sel
      simp only [Int.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _
        (s := afterFetches z j) rfl).trans ?_
      exact specM_bind_pure_unit_run _ _
    suffices ha : $form (BitVec.add ip 1#64) c =
        guardedPort (BitVec.add ip 1#64) c (portAction c $input $rep $w) by
      rw [$dispatch op d z v,run,ha]
      exact guardedPort_run ip c _ z j
    unfold $form guardedPort))

set_option hygiene false in
local macro "port_none" dispatch:ident opcode:ident selectForm:ident : tactic =>
  `(tactic| (
    refine .inl (unselected op ?_)
    intro z v
    have m := d.mode.after v j
    have feat := features d.hardware.machine.env (afterFetches z j)
    have sel : $selectForm c true 0 = .ok 0 := by
      unfold $selectForm
      rw [beq_eq_false_iff_ne.mpr h0,beq_eq_false_iff_ne.mpr h2,beq_eq_false_iff_ne.mpr h3]
      first
      | rfl
      | rcases (show ∀ x : BitVec 1, x = 0 ∨ x = 1 by decide) c.rex_w with hw | hw <;>
          rw [hw] <;> cases c.osz_prefix_present <;> rfl
    rw [$dispatch op d z v]
    apply congrArg some
    unfold $opcode
    decoder_select (afterFetches z j) m feat [] sel
    rfl))

theorem insbPlan (op : Opcode i s false c ip 0x6c n j keep) (d : DecoderState inst i s) :
    PortPlan i s ip c n j true := by
  by_cases h0 : c.rep_prefix = 0
  · exact .inr ⟨8,false,.inl rfl,insbOnce op d h0⟩
  by_cases h2 : c.rep_prefix = 242
  · port_choice true 8 true dispatch6C Decode_Legacy_0_Opcode_6C Select_Legacy_0_Opcode_6C 1
      (selectLegacy0OpcodeAE_run_of_repne_scasb c h2) Instructions.REP_INSB_1
    simp only [↓reduceIte,portAction,portBody,portRep]
    rfl
  by_cases h3 : c.rep_prefix = 243
  · port_choice true 8 true dispatch6C Decode_Legacy_0_Opcode_6C Select_Legacy_0_Opcode_6C 2
      (selectLegacy0OpcodeAE_run_of_repe_scasb c h3) Instructions.REP_INSB_0
    simp only [↓reduceIte,portAction,portBody,portRep]
    rfl
  port_none dispatch6C Decode_Legacy_0_Opcode_6C Select_Legacy_0_Opcode_6C

theorem insWidePlan (op : Opcode i s false c ip 0x6d n j keep) (d : DecoderState inst i s) :
    PortPlan i s ip c n j true := by
  by_cases h0 : c.rep_prefix = 0
  · rcases (show ∀ x : BitVec 1, x = 0 ∨ x = 1 by decide) c.rex_w with hw | hw
    · cases ho : c.osz_prefix_present with
      | false =>
        port_choice true 32 false dispatch6D Decode_Legacy_0_Opcode_6D Select_Legacy_0_Opcode_6D 9
          (selectLegacy0OpcodeAF_run_of_scasd c ho hw h0) Instructions.INSD_2
        simp only [hw,show ((0 : BitVec 1) == 1) = false from rfl,ho,h0,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,portAction,portBody,portOnce]
        rfl
      | true =>
        port_choice true 16 false dispatch6D Decode_Legacy_0_Opcode_6D Select_Legacy_0_Opcode_6D 8
          (selectLegacy0OpcodeAF_run_of_scasw c ho hw h0) Instructions.INSW_2
        simp only [hw,show ((0 : BitVec 1) == 1) = false from rfl,h0,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,portAction,portBody,portOnce]
        rfl
    · port_choice true 32 false dispatch6D Decode_Legacy_0_Opcode_6D Select_Legacy_0_Opcode_6D 7
        (selectLegacy0OpcodeAF_run_of_scasq c hw h0) Instructions.INSD_3
      simp only [hw,show ((1 : BitVec 1) == 0) = false from rfl,h0,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,portAction,portBody,portOnce]
      rfl
  by_cases h2 : c.rep_prefix = 242
  · rcases (show ∀ x : BitVec 1, x = 0 ∨ x = 1 by decide) c.rex_w with hw | hw
    · cases ho : c.osz_prefix_present with
      | false =>
        port_choice true 32 true dispatch6D Decode_Legacy_0_Opcode_6D Select_Legacy_0_Opcode_6D 1
          (selectLegacy0OpcodeAF_run_of_repne_scasd c ho hw h2) Instructions.REP_INSD_6
        simp only [hw,show ((0 : BitVec 1) == 1) = false from rfl,ho,Bool.false_eq_true,↓reduceIte,portAction,portBody,portRep]
        rfl
      | true =>
        port_choice true 16 true dispatch6D Decode_Legacy_0_Opcode_6D Select_Legacy_0_Opcode_6D 3
          (selectLegacy0OpcodeAF_run_of_repne_scasw c ho hw h2) Instructions.REP_INSW_5
        simp only [hw,show ((0 : BitVec 1) == 1) = false from rfl,Bool.false_eq_true,↓reduceIte,portAction,portBody,portRep]
        rfl
    · port_choice true 32 true dispatch6D Decode_Legacy_0_Opcode_6D Select_Legacy_0_Opcode_6D 2
        (selectLegacy0OpcodeAF_run_of_repne_scasq c hw h2) Instructions.REP_INSD_7
      simp only [hw,show ((1 : BitVec 1) == 0) = false from rfl,Bool.false_eq_true,↓reduceIte,portAction,portBody,portRep]
      rfl
  by_cases h3 : c.rep_prefix = 243
  · rcases (show ∀ x : BitVec 1, x = 0 ∨ x = 1 by decide) c.rex_w with hw | hw
    · cases ho : c.osz_prefix_present with
      | false =>
        port_choice true 32 true dispatch6D Decode_Legacy_0_Opcode_6D Select_Legacy_0_Opcode_6D 4
          (selectLegacy0OpcodeAF_run_of_repe_scasd c ho hw h3) Instructions.REP_INSD_2
        simp only [hw,show ((0 : BitVec 1) == 1) = false from rfl,ho,Bool.false_eq_true,↓reduceIte,portAction,portBody,portRep]
        rfl
      | true =>
        port_choice true 16 true dispatch6D Decode_Legacy_0_Opcode_6D Select_Legacy_0_Opcode_6D 6
          (selectLegacy0OpcodeAF_run_of_repe_scasw c ho hw h3) Instructions.REP_INSW_2
        simp only [hw,show ((0 : BitVec 1) == 1) = false from rfl,Bool.false_eq_true,↓reduceIte,portAction,portBody,portRep]
        rfl
    · port_choice true 32 true dispatch6D Decode_Legacy_0_Opcode_6D Select_Legacy_0_Opcode_6D 5
        (selectLegacy0OpcodeAF_run_of_repe_scasq c hw h3) Instructions.REP_INSD_3
      simp only [hw,show ((1 : BitVec 1) == 0) = false from rfl,Bool.false_eq_true,↓reduceIte,portAction,portBody,portRep]
      rfl
  port_none dispatch6D Decode_Legacy_0_Opcode_6D Select_Legacy_0_Opcode_6D

theorem outsbPlan (op : Opcode i s false c ip 0x6e n j keep) (d : DecoderState inst i s) :
    PortPlan i s ip c n j false := by
  by_cases h0 : c.rep_prefix = 0
  · port_choice false 8 false dispatch6E Decode_Legacy_0_Opcode_6E Select_Legacy_0_Opcode_6E 3
      (selectLegacy0OpcodeAE_run_of_scasb c h0) Instructions.OUTSB
    simp only [h0,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,portAction,portBody,portOnce]
    rfl
  by_cases h2 : c.rep_prefix = 242
  · port_choice false 8 true dispatch6E Decode_Legacy_0_Opcode_6E Select_Legacy_0_Opcode_6E 1
      (selectLegacy0OpcodeAE_run_of_repne_scasb c h2) Instructions.REP_OUTSB_1
    simp only [Bool.false_eq_true,↓reduceIte,portAction,portBody,portRep]
    rfl
  by_cases h3 : c.rep_prefix = 243
  · port_choice false 8 true dispatch6E Decode_Legacy_0_Opcode_6E Select_Legacy_0_Opcode_6E 2
      (selectLegacy0OpcodeAE_run_of_repe_scasb c h3) Instructions.REP_OUTSB_0
    simp only [Bool.false_eq_true,↓reduceIte,portAction,portBody,portRep]
    rfl
  port_none dispatch6E Decode_Legacy_0_Opcode_6E Select_Legacy_0_Opcode_6E

theorem outsWidePlan (op : Opcode i s false c ip 0x6f n j keep) (d : DecoderState inst i s) :
    PortPlan i s ip c n j false := by
  by_cases h0 : c.rep_prefix = 0
  · rcases (show ∀ x : BitVec 1, x = 0 ∨ x = 1 by decide) c.rex_w with hw | hw
    · cases ho : c.osz_prefix_present with
      | false =>
        port_choice false 32 false dispatch6F Decode_Legacy_0_Opcode_6F Select_Legacy_0_Opcode_6F 9
          (selectLegacy0OpcodeAF_run_of_scasd c ho hw h0) Instructions.OUTSD_2
        simp only [hw,show ((0 : BitVec 1) == 1) = false from rfl,ho,h0,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,portAction,portBody,portOnce]
        rfl
      | true =>
        port_choice false 16 false dispatch6F Decode_Legacy_0_Opcode_6F Select_Legacy_0_Opcode_6F 8
          (selectLegacy0OpcodeAF_run_of_scasw c ho hw h0) Instructions.OUTSW_2
        simp only [hw,show ((0 : BitVec 1) == 1) = false from rfl,h0,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,portAction,portBody,portOnce]
        rfl
    · port_choice false 32 false dispatch6F Decode_Legacy_0_Opcode_6F Select_Legacy_0_Opcode_6F 7
        (selectLegacy0OpcodeAF_run_of_scasq c hw h0) Instructions.OUTSD_3
      simp only [hw,show ((1 : BitVec 1) == 0) = false from rfl,h0,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,portAction,portBody,portOnce]
      rfl
  by_cases h2 : c.rep_prefix = 242
  · rcases (show ∀ x : BitVec 1, x = 0 ∨ x = 1 by decide) c.rex_w with hw | hw
    · cases ho : c.osz_prefix_present with
      | false =>
        port_choice false 32 true dispatch6F Decode_Legacy_0_Opcode_6F Select_Legacy_0_Opcode_6F 1
          (selectLegacy0OpcodeAF_run_of_repne_scasd c ho hw h2) Instructions.REP_OUTSD_6
        simp only [hw,show ((0 : BitVec 1) == 1) = false from rfl,ho,Bool.false_eq_true,↓reduceIte,portAction,portBody,portRep]
        rfl
      | true =>
        port_choice false 16 true dispatch6F Decode_Legacy_0_Opcode_6F Select_Legacy_0_Opcode_6F 3
          (selectLegacy0OpcodeAF_run_of_repne_scasw c ho hw h2) Instructions.REP_OUTSW_5
        simp only [hw,show ((0 : BitVec 1) == 1) = false from rfl,Bool.false_eq_true,↓reduceIte,portAction,portBody,portRep]
        rfl
    · port_choice false 32 true dispatch6F Decode_Legacy_0_Opcode_6F Select_Legacy_0_Opcode_6F 2
        (selectLegacy0OpcodeAF_run_of_repne_scasq c hw h2) Instructions.REP_OUTSD_7
      simp only [hw,show ((1 : BitVec 1) == 0) = false from rfl,Bool.false_eq_true,↓reduceIte,portAction,portBody,portRep]
      rfl
  by_cases h3 : c.rep_prefix = 243
  · rcases (show ∀ x : BitVec 1, x = 0 ∨ x = 1 by decide) c.rex_w with hw | hw
    · cases ho : c.osz_prefix_present with
      | false =>
        port_choice false 32 true dispatch6F Decode_Legacy_0_Opcode_6F Select_Legacy_0_Opcode_6F 4
          (selectLegacy0OpcodeAF_run_of_repe_scasd c ho hw h3) Instructions.REP_OUTSD_2
        simp only [hw,show ((0 : BitVec 1) == 1) = false from rfl,ho,Bool.false_eq_true,↓reduceIte,portAction,portBody,portRep]
        rfl
      | true =>
        port_choice false 16 true dispatch6F Decode_Legacy_0_Opcode_6F Select_Legacy_0_Opcode_6F 6
          (selectLegacy0OpcodeAF_run_of_repe_scasw c ho hw h3) Instructions.REP_OUTSW_2
        simp only [hw,show ((0 : BitVec 1) == 1) = false from rfl,Bool.false_eq_true,↓reduceIte,portAction,portBody,portRep]
        rfl
    · port_choice false 32 true dispatch6F Decode_Legacy_0_Opcode_6F Select_Legacy_0_Opcode_6F 5
        (selectLegacy0OpcodeAF_run_of_repe_scasq c hw h3) Instructions.REP_OUTSD_3
      simp only [hw,show ((1 : BitVec 1) == 0) = false from rfl,Bool.false_eq_true,↓reduceIte,portAction,portBody,portRep]
      rfl
  port_none dispatch6F Decode_Legacy_0_Opcode_6F Select_Legacy_0_Opcode_6F

end Kernel.Proofs.Direct.UserInstr.Strings
