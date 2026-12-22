import Kernel.Proofs.PrepRamUserInstrScasRep
import Kernel.Proofs.PrepRamUserInstrBytes
import X86Proofs.Step.Decode.Legacy0OpcodeAE
import X86Proofs.Step.Decode.Legacy0OpcodeAF

namespace Kernel.Proofs.Direct.UserInstr.Strings
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 370000
set_option pp.maxSteps 450

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j : Nat} {keep : Bool}

theorem scasb (op : Opcode i s false c ip 0xae n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  have rex := op.legacy.1.1.2.1
  by_cases h0 : c.rep_prefix = 0
  · refine transfer op d extra.data (width := 8) (.inl rfl) .scan false ?_
    intro z v
    have m := d.mode.after v j
    rw [decodeLegacy0_run_of_opcodeAE _ _ _ _ rex (op.read z v) m,
      decodeLegacy0OpcodeAE_run_of_scasb _ _ _ h0 m (features d.hardware.machine.env _)]
    unfold Instructions.SCASB
    rw [rex,h0]
    cases c.lock_prefix_present <;> rfl
  by_cases h2 : c.rep_prefix = 242
  · refine scanTransfer op d extra.data (width := 8) (.inl rfl) 0 ?_
    intro z v
    have m := d.mode.after v j
    rw [decodeLegacy0_run_of_opcodeAE _ _ _ _ rex (op.read z v) m,
      decodeLegacy0OpcodeAE_run_of_repne_scasb _ _ _ h2 m (features d.hardware.machine.env _)]
    unfold Instructions.REPNE_SCASB
    rw [rex]
    cases c.lock_prefix_present <;> rfl
  by_cases h3 : c.rep_prefix = 243
  · refine scanTransfer op d extra.data (width := 8) (.inl rfl) 1 ?_
    intro z v
    have m := d.mode.after v j
    rw [decodeLegacy0_run_of_opcodeAE _ _ _ _ rex (op.read z v) m,
      decodeLegacy0OpcodeAE_run_of_repe_scasb _ _ _ h3 m (features d.hardware.machine.env _)]
    unfold Instructions.REPE_SCASB
    rw [rex]
    cases c.lock_prefix_present <;> rfl
  refine unselected op ?_
  intro z v
  have m := d.mode.after v j
  have feat := features d.hardware.machine.env (afterFetches z j)
  have sel : Select_Legacy_0_Opcode_AE c true 0 = .ok 0 := noByteForm h0 h2 h3
  rw [decodeLegacy0_run_of_opcodeAE _ _ _ _ rex (op.read z v) m]
  unfold Decode_Legacy_0_Opcode_AE
  decoder_select_partial (afterFetches z j) m feat [] sel
  rfl

set_option hygiene false in
local macro "scan_widths" rule:term:max last:term:max hp:ident
    dd:ident dForm:ident dw:ident wForm:ident dq:ident qForm:ident : tactic =>
  `(tactic| (
    rcases (show ∀ x : BitVec 1, x = 0 ∨ x = 1 by decide) c.rex_w with hw | hw
    · cases ho : c.osz_prefix_present with
      | false =>
        refine $rule op d extra.data (show Size 32 by unfold Size; decide) $last ?_
        intro z v
        have m := d.mode.after v j
        rw [decodeLegacy0_run_of_opcodeAF _ _ _ _ rex (op.read z v) m,
          $dd _ _ _ ho hw $hp m (features d.hardware.machine.env _)]
        unfold $dForm
        rw [rex,hw,ho]
        try rw [($hp)]
        cases c.lock_prefix_present <;> rfl
      | true =>
        refine $rule op d extra.data (show Size 16 by unfold Size; decide) $last ?_
        intro z v
        have m := d.mode.after v j
        rw [decodeLegacy0_run_of_opcodeAF _ _ _ _ rex (op.read z v) m,
          $dw _ _ _ ho hw $hp m (features d.hardware.machine.env _)]
        unfold $wForm
        rw [rex,hw]
        try rw [($hp)]
        cases c.lock_prefix_present <;> rfl
    · refine $rule op d extra.data (show Size 64 by unfold Size; decide) $last ?_
      intro z v
      have m := d.mode.after v j
      rw [decodeLegacy0_run_of_opcodeAF _ _ _ _ rex (op.read z v) m,
        $dq _ _ _ hw $hp m (features d.hardware.machine.env _)]
      unfold $qForm
      rw [rex,hw]
      try rw [($hp)]
      cases c.lock_prefix_present <;> rfl))

theorem scasWide (op : Opcode i s false c ip 0xaf n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  have rex := op.legacy.1.1.2.1
  by_cases h0 : c.rep_prefix = 0
  · scan_widths (transfer (kind := .scan)) false h0
      decodeLegacy0OpcodeAF_run_of_scasd Instructions.SCASD_2
      decodeLegacy0OpcodeAF_run_of_scasw Instructions.SCASW_2
      decodeLegacy0OpcodeAF_run_of_scasq Instructions.SCASQ
  by_cases h2 : c.rep_prefix = 242
  · scan_widths scanTransfer 0 h2
      decodeLegacy0OpcodeAF_run_of_repne_scasd Instructions.REPNE_SCASD_2
      decodeLegacy0OpcodeAF_run_of_repne_scasw Instructions.REPNE_SCASW_2
      decodeLegacy0OpcodeAF_run_of_repne_scasq Instructions.REPNE_SCASQ
  by_cases h3 : c.rep_prefix = 243
  · scan_widths scanTransfer 1 h3
      decodeLegacy0OpcodeAF_run_of_repe_scasd Instructions.REPE_SCASD_2
      decodeLegacy0OpcodeAF_run_of_repe_scasw Instructions.REPE_SCASW_2
      decodeLegacy0OpcodeAF_run_of_repe_scasq Instructions.REPE_SCASQ
  refine unselected op ?_
  intro z v
  have m := d.mode.after v j
  have feat := features d.hardware.machine.env (afterFetches z j)
  have sel : Select_Legacy_0_Opcode_AF c true 0 = .ok 0 := by
    unfold Select_Legacy_0_Opcode_AF
    rw [beq_eq_false_iff_ne.mpr h0,beq_eq_false_iff_ne.mpr h2,beq_eq_false_iff_ne.mpr h3]
    rcases (show ∀ x : BitVec 1, x = 0 ∨ x = 1 by decide) c.rex_w with hw | hw <;>
      rw [hw] <;> cases c.osz_prefix_present <;> rfl
  rw [decodeLegacy0_run_of_opcodeAF _ _ _ _ rex (op.read z v) m]
  unfold Decode_Legacy_0_Opcode_AF
  decoder_select_partial (afterFetches z j) m feat [] sel
  rfl

end Kernel.Proofs.Direct.UserInstr.Strings
