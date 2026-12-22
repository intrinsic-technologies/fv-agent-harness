import Kernel.Proofs.FxStateUserInstrControl
import Kernel.Proofs.FxStateUserInstrCmov
import X86Proofs.Step.Decode.Legacy0OpcodeDA

namespace Kernel.Proofs.Direct.UserInstr.Fx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 330000
set_option backward.isDefEq.lazyWhnfCore false

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j k : Nat} {b x : BitVec 8} {keep : Bool}

set_option hygiene false in
local macro "x87_move" dispatch:ident sel:ident opcode:num cc:num : tactic => `(tactic| (
  refine Sets.replay (Sets.move env (BitVec.add ip 2#64) c (b.extractLsb' 6 2)
    (b.extractLsb' 3 3) (b.extractLsb' 0 3) $opcode $cc) op d next k ?_
  intro z v
  change (Decode_Legacy_0 ip c).run _ = _
  rw [$dispatch _ _ _ _ op.legacy.1.1.2.1 (op.read z v) (d.mode.after v j)]
  exact congrArg some ($sel _ _ ip c b md reg (d.mode.after v k) (features env _) (read z v))))

theorem ModByte.move (read : ModByte i s ip j k b)
    (op : Opcode i s false c ip x n j keep) (d : DecoderState inst i s)
    (choice : x = 0xda ∨ x = 0xdb)
    (md : b.extractLsb' 6 2 = 3)
    (sub : b.extractLsb' 3 3 ∈ ([0,1,2,3] : List (BitVec 3))) : PathReplay i s := by
  have next := Canonical.next (op.low d) (k := 2) (by decide)
  have env := d.hardware.machine.env
  simp only [List.mem_cons,List.not_mem_nil,or_false] at sub
  rcases choice with rfl | rfl <;> rcases sub with reg|reg|reg|reg
  · x87_move decodeLegacy0_run_of_opcodeDA decodeLegacy0OpcodeDA_run_of_r0_register 0xda 2
  · x87_move decodeLegacy0_run_of_opcodeDA decodeLegacy0OpcodeDA_run_of_r1_register 0xda 4
  · x87_move decodeLegacy0_run_of_opcodeDA decodeLegacy0OpcodeDA_run_of_r2_register 0xda 6
  · x87_move decodeLegacy0_run_of_opcodeDA decodeLegacy0OpcodeDA_run_of_r3_register 0xda 10
  · x87_move decodeLegacy0_run_of_opcodeDB decodeLegacy0OpcodeDB_run_of_r0_register 0xdb 3
  · x87_move decodeLegacy0_run_of_opcodeDB decodeLegacy0OpcodeDB_run_of_r1_register 0xdb 5
  · x87_move decodeLegacy0_run_of_opcodeDB decodeLegacy0OpcodeDB_run_of_r2_register 0xdb 7
  · x87_move decodeLegacy0_run_of_opcodeDB decodeLegacy0OpcodeDB_run_of_r3_register 0xdb 11

end Kernel.Proofs.Direct.UserInstr.Fx
