import Kernel.Proofs.FxStateUserInstrCom
import Kernel.Proofs.FxStateUserInstrMove
import X86Proofs.Step.Decode.Legacy0OpcodeD8
import X86Proofs.Step.Decode.Legacy0OpcodeDC
import X86Proofs.Step.Decode.Legacy0OpcodeDE

namespace Kernel.Proofs.Direct.UserInstr.Fx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000
set_option backward.isDefEq.lazyWhnfCore false

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j k : Nat} {b x : BitVec 8} {keep : Bool}

set_option hygiene false in
local macro "x87_com" dispatch:ident sel:term:max opcode:num ordered:term:max pops:num : tactic =>
  `(tactic| (
    refine Sets.replay (Sets.com env (BitVec.add ip 2#64) c (b.extractLsb' 6 2)
      (b.extractLsb' 3 3) (b.extractLsb' 0 3) $opcode $ordered $pops) op d next k ?_
    intro z v
    change (Decode_Legacy_0 ip c).run _ = _
    rw [$dispatch _ _ _ _ op.legacy.1.1.2.1 (op.read z v) (d.mode.after v j)]
    exact congrArg some ($sel (d.mode.after v k) (features env _) (read z v))))

theorem ModByte.com (read : ModByte i s ip j k b)
    (op : Opcode i s false c ip x n j keep) (d : DecoderState inst i s)
    (md : b.extractLsb' 6 2 = 3)
    (choice : ((x = 0xd8 ∨ x = 0xdc) ∧ (b.extractLsb' 3 3 = 2 ∨ b.extractLsb' 3 3 = 3)) ∨
      (x = 0xdd ∧ (b.extractLsb' 3 3 = 4 ∨ b.extractLsb' 3 3 = 5)) ∨
      (x = 0xde ∧ b.extractLsb' 3 3 = 2)) : PathReplay i s := by
  have next := Canonical.next (op.low d) (k := 2) (by decide)
  have env := d.hardware.machine.env
  rcases choice with ⟨rfl|rfl,reg|reg⟩ | ⟨rfl,reg|reg⟩ | ⟨rfl,reg⟩
  · x87_com decodeLegacy0_run_of_opcodeD8 (decodeLegacy0OpcodeD8_run_of_r2_register _ _ ip c b md reg) 0xd8 true 0
  · x87_com decodeLegacy0_run_of_opcodeD8 (decodeLegacy0OpcodeD8_run_of_r3_register _ _ ip c b md reg) 0xd8 true 1
  · x87_com decodeLegacy0_run_of_opcodeDC (decodeLegacy0OpcodeDC_run_of_r2_register _ _ ip c b md reg) 0xdc true 0
  · x87_com decodeLegacy0_run_of_opcodeDC (decodeLegacy0OpcodeDC_run_of_r3_register _ _ ip c b md reg) 0xdc true 1
  · x87_com decodeLegacy0_run_of_opcodeDD (decodeLegacy0OpcodeDD_run_of_r4_register _ _ ip c b md reg) 0xdd false 0
  · x87_com decodeLegacy0_run_of_opcodeDD (decodeLegacy0OpcodeDD_run_of_r5_register _ _ ip c b md reg) 0xdd false 1
  · x87_com decodeLegacy0_run_of_opcodeDE (decodeLegacy0OpcodeDE_run_of_r2_register _ _ ip c b md reg) 0xde true 1

theorem ModByte.compp (read : ModByte i s ip j k b)
    (op : Opcode i s false c ip x n j keep) (d : DecoderState inst i s)
    (md : b.extractLsb' 6 2 = 3) (rm : b.extractLsb' 0 3 = 1)
    (choice : (x = 0xda ∧ b.extractLsb' 3 3 = 5) ∨ (x = 0xde ∧ b.extractLsb' 3 3 = 3)) :
    PathReplay i s := by
  have next := Canonical.next (op.low d) (k := 2) (by decide)
  have env := d.hardware.machine.env
  rcases choice with ⟨rfl,reg⟩|⟨rfl,reg⟩
  · x87_com decodeLegacy0_run_of_opcodeDA (decodeLegacy0OpcodeDA_run_of_r5_rm1_register _ _ ip c b md reg rm) 0xda false 2
  · x87_com decodeLegacy0_run_of_opcodeDE (decodeLegacy0OpcodeDE_run_of_r3_rm1_register _ _ ip c b md reg rm) 0xde true 2

end Kernel.Proofs.Direct.UserInstr.Fx
