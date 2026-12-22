import Kernel.Proofs.PrepRamUserInstrTransfer
import Kernel.Proofs.UserInstrOperandState
import X86Proofs.Step.Decode.Legacy0OpcodeA4
import X86Proofs.Step.Decode.Legacy0OpcodeAA
import X86Proofs.Step.Decode.Legacy0OpcodeAC

namespace Kernel.Proofs.Direct.UserInstr.Strings
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000
set_option pp.maxSteps 450

variable {c : Instruction_Context}

theorem noByteForm (h0 : c.rep_prefix ≠ 0) (h2 : c.rep_prefix ≠ 242) (h3 : c.rep_prefix ≠ 243) :
    Select_Legacy_0_Opcode_A4 c true 0 = .ok 0 := by
  unfold Select_Legacy_0_Opcode_A4
  rw [beq_eq_false_iff_ne.mpr h0,beq_eq_false_iff_ne.mpr h2,beq_eq_false_iff_ne.mpr h3]
  rfl

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {ip : Addr} {n j : Nat} {keep : Bool}

set_option hygiene false in
local macro "byte_forms" kind:term:max dispatch:ident opcode:ident selectForm:ident
    normal:ident onceForm:ident rep2:ident f2Form:ident rep3:ident f3Form:ident : tactic =>
  `(tactic| (
    have rex := op.legacy.1.1.2.1
    by_cases h0 : c.rep_prefix = 0
    · refine transfer op d extra.data (width := 8) (.inl rfl) $kind false ?_
      intro z v
      have m := d.mode.after v j
      rw [$dispatch _ _ _ _ rex (op.read z v) m,
        $normal _ _ _ h0 m (features d.hardware.machine.env _)]
      unfold $onceForm
      rw [rex,h0]
      cases c.lock_prefix_present <;> rfl
    by_cases h2 : c.rep_prefix = 242
    · refine transfer op d extra.data (width := 8) (.inl rfl) $kind true ?_
      intro z v
      have m := d.mode.after v j
      rw [$dispatch _ _ _ _ rex (op.read z v) m,
        $rep2 _ _ _ h2 m (features d.hardware.machine.env _)]
      unfold $f2Form
      rw [rex]
      cases c.lock_prefix_present <;> rfl
    by_cases h3 : c.rep_prefix = 243
    · refine transfer op d extra.data (width := 8) (.inl rfl) $kind true ?_
      intro z v
      have m := d.mode.after v j
      rw [$dispatch _ _ _ _ rex (op.read z v) m,
        $rep3 _ _ _ h3 m (features d.hardware.machine.env _)]
      unfold $f3Form
      rw [rex]
      cases c.lock_prefix_present <;> rfl
    refine unselected op ?_
    intro z v
    have m := d.mode.after v j
    have feat := features d.hardware.machine.env (afterFetches z j)
    have sel : $selectForm c true 0 = .ok 0 := noByteForm h0 h2 h3
    rw [$dispatch _ _ _ _ rex (op.read z v) m]
    apply congrArg some
    unfold $opcode
    decoder_select (afterFetches z j) m feat [] sel
    rfl))

theorem movsb (op : Opcode i s false c ip 0xa4 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  byte_forms Kind.move decodeLegacy0_run_of_opcodeA4 Decode_Legacy_0_Opcode_A4 Select_Legacy_0_Opcode_A4
    decodeLegacy0OpcodeA4_run_of_movsb Instructions.MOVSB
    decodeLegacy0OpcodeA4_run_of_rep_movsb_f2 Instructions.REP_MOVSB_1
    decodeLegacy0OpcodeA4_run_of_rep_movsb Instructions.REP_MOVSB_0

theorem stosb (op : Opcode i s false c ip 0xaa n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  byte_forms Kind.store decodeLegacy0_run_of_opcodeAA Decode_Legacy_0_Opcode_AA Select_Legacy_0_Opcode_AA
    decodeLegacy0OpcodeAA_run_of_stosb Instructions.STOSB
    decodeLegacy0OpcodeAA_run_of_rep_stosb_f2 Instructions.REP_STOSB_1
    decodeLegacy0OpcodeAA_run_of_rep_stosb Instructions.REP_STOSB_0

theorem lodsb (op : Opcode i s false c ip 0xac n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  byte_forms Kind.load decodeLegacy0_run_of_opcodeAC Decode_Legacy_0_Opcode_AC Select_Legacy_0_Opcode_AC
    decodeLegacy0OpcodeAC_run_of_lodsb Instructions.LODSB
    decodeLegacy0OpcodeAC_run_of_rep_lodsb_f2 Instructions.REP_LODSB_1
    decodeLegacy0OpcodeAC_run_of_rep_lodsb Instructions.REP_LODSB_0

end Kernel.Proofs.Direct.UserInstr.Strings
