import Kernel.Proofs.PrepRamUserInstrBytes
import X86Proofs.Step.Decode.Legacy0OpcodeA5
import X86Proofs.Step.Decode.Legacy0OpcodeAB
import X86Proofs.Step.Decode.Legacy0OpcodeAD

namespace Kernel.Proofs.Direct.UserInstr.Strings
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000
set_option pp.maxSteps 450

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j : Nat} {keep : Bool}

set_option hygiene false in
local macro "wide_cases" kind:term:max repeated:term:max hp:ident dispatch:ident
    dDecode:ident dForm:ident wDecode:ident wForm:ident qDecode:ident qForm:ident : tactic =>
  `(tactic| (
    rcases (show ∀ x : BitVec 1, x = 0 ∨ x = 1 by decide) c.rex_w with hw | hw
    · cases ho : c.osz_prefix_present with
      | false =>
        refine transfer op d extra.data (width := 32) (by unfold Size; decide) $kind $repeated ?_
        intro z v
        have m := d.mode.after v j
        rw [$dispatch _ _ _ _ rex (op.read z v) m,
          $dDecode _ _ _ ho hw $hp m (features d.hardware.machine.env _)]
        unfold $dForm
        rw [rex,hw,ho]
        try rw [($hp)]
        cases c.lock_prefix_present <;> rfl
      | true =>
        refine transfer op d extra.data (width := 16) (by unfold Size; decide) $kind $repeated ?_
        intro z v
        have m := d.mode.after v j
        rw [$dispatch _ _ _ _ rex (op.read z v) m,
          $wDecode _ _ _ ho hw $hp m (features d.hardware.machine.env _)]
        unfold $wForm
        rw [rex,hw]
        try rw [($hp)]
        cases c.lock_prefix_present <;> rfl
    · refine transfer op d extra.data (width := 64) (by unfold Size; decide) $kind $repeated ?_
      intro z v
      have m := d.mode.after v j
      rw [$dispatch _ _ _ _ rex (op.read z v) m,
        $qDecode _ _ _ hw $hp m (features d.hardware.machine.env _)]
      unfold $qForm
      rw [rex,hw]
      try rw [($hp)]
      cases c.lock_prefix_present <;> rfl))

set_option hygiene false in
local macro "wide_none" dispatch:ident opcode:ident selectForm:ident : tactic =>
  `(tactic| (
    refine unselected op ?_
    intro z v
    have m := d.mode.after v j
    have feat := features d.hardware.machine.env (afterFetches z j)
    have sel : $selectForm c true 0 = .ok 0 := by
      unfold $selectForm
      rw [beq_eq_false_iff_ne.mpr h0,beq_eq_false_iff_ne.mpr h2,beq_eq_false_iff_ne.mpr h3]
      rcases (show ∀ x : BitVec 1, x = 0 ∨ x = 1 by decide) c.rex_w with hw | hw <;>
        rw [hw] <;> cases c.osz_prefix_present <;> rfl
    rw [$dispatch _ _ _ _ rex (op.read z v) m]
    apply congrArg some
    unfold $opcode
    decoder_select (afterFetches z j) m feat [] sel
    rfl))

theorem movsWide (op : Opcode i s false c ip 0xa5 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  have rex := op.legacy.1.1.2.1
  by_cases h0 : c.rep_prefix = 0
  · wide_cases Kind.move false h0 decodeLegacy0_run_of_opcodeA5
      decodeLegacy0OpcodeA5_run_of_movsd Instructions.MOVSD_2
      decodeLegacy0OpcodeA5_run_of_movsw Instructions.MOVSW_2
      decodeLegacy0OpcodeA5_run_of_movsq Instructions.MOVSQ
  by_cases h2 : c.rep_prefix = 242
  · wide_cases Kind.move true h2 decodeLegacy0_run_of_opcodeA5
      decodeLegacy0OpcodeA5_run_of_rep_movsd_f2 Instructions.REP_MOVSD_5
      decodeLegacy0OpcodeA5_run_of_rep_movsw_f2 Instructions.REP_MOVSW_5
      decodeLegacy0OpcodeA5_run_of_rep_movsq_f2 Instructions.REP_MOVSQ_1
  by_cases h3 : c.rep_prefix = 243
  · wide_cases Kind.move true h3 decodeLegacy0_run_of_opcodeA5
      decodeLegacy0OpcodeA5_run_of_rep_movsd Instructions.REP_MOVSD_2
      decodeLegacy0OpcodeA5_run_of_rep_movsw Instructions.REP_MOVSW_2
      decodeLegacy0OpcodeA5_run_of_rep_movsq Instructions.REP_MOVSQ_0
  wide_none decodeLegacy0_run_of_opcodeA5 Decode_Legacy_0_Opcode_A5 Select_Legacy_0_Opcode_A5

theorem stosWide (op : Opcode i s false c ip 0xab n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  have rex := op.legacy.1.1.2.1
  by_cases h0 : c.rep_prefix = 0
  · wide_cases Kind.store false h0 decodeLegacy0_run_of_opcodeAB
      decodeLegacy0OpcodeAB_run_of_stosd Instructions.STOSD_2
      decodeLegacy0OpcodeAB_run_of_stosw Instructions.STOSW_2
      decodeLegacy0OpcodeAB_run_of_stosq Instructions.STOSQ
  by_cases h2 : c.rep_prefix = 242
  · wide_cases Kind.store true h2 decodeLegacy0_run_of_opcodeAB
      decodeLegacy0OpcodeAB_run_of_rep_stosd_f2 Instructions.REP_STOSD_5
      decodeLegacy0OpcodeAB_run_of_rep_stosw_f2 Instructions.REP_STOSW_5
      decodeLegacy0OpcodeAB_run_of_rep_stosq_f2 Instructions.REP_STOSQ_1
  by_cases h3 : c.rep_prefix = 243
  · wide_cases Kind.store true h3 decodeLegacy0_run_of_opcodeAB
      decodeLegacy0OpcodeAB_run_of_rep_stosd Instructions.REP_STOSD_2
      decodeLegacy0OpcodeAB_run_of_rep_stosw Instructions.REP_STOSW_2
      decodeLegacy0OpcodeAB_run_of_rep_stosq Instructions.REP_STOSQ_0
  wide_none decodeLegacy0_run_of_opcodeAB Decode_Legacy_0_Opcode_AB Select_Legacy_0_Opcode_AB

theorem lodsWide (op : Opcode i s false c ip 0xad n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  have rex := op.legacy.1.1.2.1
  by_cases h0 : c.rep_prefix = 0
  · wide_cases Kind.load false h0 decodeLegacy0_run_of_opcodeAD
      decodeLegacy0OpcodeAD_run_of_lodsd Instructions.LODSD_2
      decodeLegacy0OpcodeAD_run_of_lodsw Instructions.LODSW_2
      decodeLegacy0OpcodeAD_run_of_lodsq Instructions.LODSQ
  by_cases h2 : c.rep_prefix = 242
  · wide_cases Kind.load true h2 decodeLegacy0_run_of_opcodeAD
      decodeLegacy0OpcodeAD_run_of_rep_lodsd_f2 Instructions.REP_LODSD_5
      decodeLegacy0OpcodeAD_run_of_rep_lodsw_f2 Instructions.REP_LODSW_5
      decodeLegacy0OpcodeAD_run_of_rep_lodsq_f2 Instructions.REP_LODSQ_1
  by_cases h3 : c.rep_prefix = 243
  · wide_cases Kind.load true h3 decodeLegacy0_run_of_opcodeAD
      decodeLegacy0OpcodeAD_run_of_rep_lodsd Instructions.REP_LODSD_2
      decodeLegacy0OpcodeAD_run_of_rep_lodsw Instructions.REP_LODSW_2
      decodeLegacy0OpcodeAD_run_of_rep_lodsq Instructions.REP_LODSQ_0
  wide_none decodeLegacy0_run_of_opcodeAD Decode_Legacy_0_Opcode_AD Select_Legacy_0_Opcode_AD

end Kernel.Proofs.Direct.UserInstr.Strings
