import Kernel.Proofs.FxStateUserInstrComi
import Kernel.Proofs.FxStateUserInstrControl

namespace Kernel.Proofs.Direct.UserInstr.Fx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 280000
set_option backward.isDefEq.lazyWhnfCore false

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j k : Nat} {b x : BitVec 8} {keep : Bool}

set_option hygiene false in
local macro "x87_comi" dispatch:ident sel:ident opcode:num ordered:term:max pop:term:max : tactic =>
  `(tactic| (
    refine Sets.replay (Sets.comi env (BitVec.add ip 2#64) c (b.extractLsb' 6 2)
      (b.extractLsb' 3 3) (b.extractLsb' 0 3) $opcode $ordered $pop) op d next k ?_
    intro z v
    change (Decode_Legacy_0 ip c).run _ = _
    rw [$dispatch _ _ _ _ op.legacy.1.1.2.1 (op.read z v) (d.mode.after v j)]
    exact congrArg some ($sel _ _ ip c b md reg (d.mode.after v k) (features env _) (read z v))))

theorem ModByte.comi (read : ModByte i s ip j k b)
    (op : Opcode i s false c ip x n j keep) (d : DecoderState inst i s)
    (choice : x = 0xdb ∨ x = 0xdf)
    (md : b.extractLsb' 6 2 = 3) (sub : b.extractLsb' 3 3 = 5 ∨ b.extractLsb' 3 3 = 6) :
    PathReplay i s := by
  have next := Canonical.next (op.low d) (k := 2) (by decide)
  have env := d.hardware.machine.env
  rcases choice with rfl | rfl <;> rcases sub with reg|reg
  · x87_comi decodeLegacy0_run_of_opcodeDB decodeLegacy0OpcodeDB_run_of_r5_register 0xdb false false
  · x87_comi decodeLegacy0_run_of_opcodeDB decodeLegacy0OpcodeDB_run_of_r6_register 0xdb true false
  · x87_comi decodeLegacy0_run_of_opcodeDF decodeLegacy0OpcodeDF_run_of_r5_register 0xdf false true
  · x87_comi decodeLegacy0_run_of_opcodeDF decodeLegacy0OpcodeDF_run_of_r6_register 0xdf true true

end Kernel.Proofs.Direct.UserInstr.Fx
