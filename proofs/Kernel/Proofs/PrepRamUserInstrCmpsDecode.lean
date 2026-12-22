import Kernel.Proofs.PrepRamUserInstrCmpsRep
import Kernel.Proofs.UserInstrOperandState
import X86Proofs.Step.Decode.Legacy0OpcodeA6
import X86Proofs.Step.Decode.Legacy0OpcodeA7

namespace Kernel.Proofs.Direct.UserInstr.Strings
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.maxSteps 450

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j : Nat} {keep : Bool}

set_option hygiene false in
local macro "cmp_choice" w:num rep:term:max equal:term:max dispatch:ident decode:term:max : tactic =>
  `(tactic| (
    refine compareTransfer op d extra.data (width := $w) (by unfold Size; decide) $rep $equal ?_
    intro z v
    have m := d.mode.after v j
    rw [$dispatch _ _ _ _ op.legacy.1.1.2.1 (op.read z v) m,
      $decode m (features d.hardware.machine.env _)]
    rfl))

set_option hygiene false in
local macro "cmp_none" dispatch:ident opcode:ident selectForm:ident : tactic =>
  `(tactic| (
    refine unselected op ?_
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
    rw [$dispatch _ _ _ _ op.legacy.1.1.2.1 (op.read z v) m]
    apply congrArg some
    unfold $opcode
    decoder_select (afterFetches z j) m feat [] sel
    rfl))

theorem cmpsb (op : Opcode i s false c ip 0xa6 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  by_cases h0 : c.rep_prefix = 0
  · cmp_choice 8 false true decodeLegacy0_run_of_opcodeA6 (decodeLegacy0OpcodeA6_run_of_cmpsb _ _ _ h0)
  by_cases h2 : c.rep_prefix = 242
  · cmp_choice 8 true false decodeLegacy0_run_of_opcodeA6 (decodeLegacy0OpcodeA6_run_of_repne_cmpsb _ _ _ h2)
  by_cases h3 : c.rep_prefix = 243
  · cmp_choice 8 true true decodeLegacy0_run_of_opcodeA6 (decodeLegacy0OpcodeA6_run_of_repe_cmpsb _ _ _ h3)
  cmp_none decodeLegacy0_run_of_opcodeA6 Decode_Legacy_0_Opcode_A6 Select_Legacy_0_Opcode_A6

set_option hygiene false in
local macro "cmp_widths" rep:term:max equal:term:max hp:ident
    dw:ident dd:ident dq:ident : tactic =>
  `(tactic| (
    rcases (show ∀ x : BitVec 1, x = 0 ∨ x = 1 by decide) c.rex_w with hw | hw
    · cases ho : c.osz_prefix_present with
      | true => cmp_choice 16 $rep $equal decodeLegacy0_run_of_opcodeA7 ($dw _ _ _ ho hw $hp)
      | false => cmp_choice 32 $rep $equal decodeLegacy0_run_of_opcodeA7 ($dd _ _ _ ho hw $hp)
    · cmp_choice 64 $rep $equal decodeLegacy0_run_of_opcodeA7 ($dq _ _ _ hw $hp)))

theorem cmpsWide (op : Opcode i s false c ip 0xa7 n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  by_cases h0 : c.rep_prefix = 0
  · cmp_widths false true h0 decodeLegacy0OpcodeA7_run_of_cmpsw
      decodeLegacy0OpcodeA7_run_of_cmpsd decodeLegacy0OpcodeA7_run_of_cmpsq
  by_cases h2 : c.rep_prefix = 242
  · cmp_widths true false h2 decodeLegacy0OpcodeA7_run_of_repne_cmpsw
      decodeLegacy0OpcodeA7_run_of_repne_cmpsd decodeLegacy0OpcodeA7_run_of_repne_cmpsq
  by_cases h3 : c.rep_prefix = 243
  · cmp_widths true true h3 decodeLegacy0OpcodeA7_run_of_repe_cmpsw
      decodeLegacy0OpcodeA7_run_of_repe_cmpsd decodeLegacy0OpcodeA7_run_of_repe_cmpsq
  cmp_none decodeLegacy0_run_of_opcodeA7 Decode_Legacy_0_Opcode_A7 Select_Legacy_0_Opcode_A7

end Kernel.Proofs.Direct.UserInstr.Strings
