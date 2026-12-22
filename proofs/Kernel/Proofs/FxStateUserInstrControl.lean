import Kernel.Proofs.FxStateUserInstrMod
import Kernel.Proofs.FxStateUserInstrOut
import Kernel.Proofs.FxStateUserInstrTop
import X86Proofs.Step.Decode.Legacy0OpcodeD9
import X86Proofs.Step.Decode.Legacy0OpcodeDB
import X86Proofs.Step.Decode.Legacy0OpcodeDD
import X86Proofs.Step.Decode.Legacy0OpcodeDF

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
local macro "x87_control" form:ident sel:ident : tactic => `(tactic| (
  refine Sets.replay ($form (BitVec.add ip 2#64) c) op d next k ?_
  intro z v
  change (Decode_Legacy_0 ip c).run _ = _
  rw [decodeLegacy0_run_of_opcodeDB _ _ _ _ op.legacy.1.1.2.1 (op.read z v) (d.mode.after v j)]
  exact congrArg some ($sel _ _ ip c b md reg rm (d.mode.after v k)
    (features d.hardware.machine.env _) (read z v))))

theorem ModByte.control (read : ModByte i s ip j k b)
    (op : Opcode i s false c ip 0xdb n j keep) (d : DecoderState inst i s)
    (md : b.extractLsb' 6 2 = 3) (reg : b.extractLsb' 3 3 = 4)
    (sub : b.extractLsb' 0 3 ∈ ([0,1,2,3,4] : List (BitVec 3))) : PathReplay i s := by
  have next := Canonical.next (op.low d) (k := 2) (by decide)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at sub
  rcases sub with rm|rm|rm|rm|rm
  · x87_control Sets.obsolete decodeLegacy0OpcodeDB_run_of_r4_rm0_register
  · x87_control Sets.obsolete decodeLegacy0OpcodeDB_run_of_r4_rm1_register
  · x87_control Sets.fnclex decodeLegacy0OpcodeDB_run_of_r4_rm2_register
  · x87_control Sets.fninit decodeLegacy0OpcodeDB_run_of_r4_rm3_register
  · x87_control Sets.obsolete decodeLegacy0OpcodeDB_run_of_r4_rm4_register

set_option hygiene false in
local macro "x87_stack" form:ident sel:ident : tactic => `(tactic| (
  refine Sets.replay ($form env (BitVec.add ip 2#64) c (b.extractLsb' 6 2)
    (b.extractLsb' 3 3) (b.extractLsb' 0 3) 0xd9) op d next k ?_
  intro z v
  change (Decode_Legacy_0 ip c).run _ = _
  rw [decodeLegacy0_run_of_opcodeD9 _ _ _ _ op.legacy.1.1.2.1 (op.read z v) (d.mode.after v j)]
  exact $sel _ _ ip c b md reg rm (d.mode.after v k) (features env _) (read z v)))

theorem ModByte.stack (read : ModByte i s ip j k b)
    (op : Opcode i s false c ip 0xd9 n j keep) (d : DecoderState inst i s)
    (md : b.extractLsb' 6 2 = 3)
    (sub : (b.extractLsb' 3 3 = 2 ∧ b.extractLsb' 0 3 = 0) ∨
      (b.extractLsb' 3 3 = 6 ∧ (b.extractLsb' 0 3 = 6 ∨ b.extractLsb' 0 3 = 7))) :
    PathReplay i s := by
  have next := Canonical.next (op.low d) (k := 2) (by decide)
  have env := d.hardware.machine.env
  rcases sub with ⟨reg,rm⟩ | ⟨reg,rm|rm⟩
  · x87_stack Sets.fnop decodeLegacy0OpcodeD9_run_of_r2_rm0_register
  · x87_stack Sets.fdecstp decodeLegacy0OpcodeD9_run_of_r6_rm6_register
  · x87_stack Sets.fincstp decodeLegacy0OpcodeD9_run_of_r6_rm7_register

theorem ModByte.free (read : ModByte i s ip j k b)
    (op : Opcode i s false c ip x n j keep) (d : DecoderState inst i s)
    (choice : x = 0xdd ∨ x = 0xdf)
    (md : b.extractLsb' 6 2 = 3) (reg : b.extractLsb' 3 3 = 0) : PathReplay i s := by
  have next := Canonical.next (op.low d) (k := 2) (by decide)
  have env := d.hardware.machine.env
  rcases choice with rfl | rfl
  · refine Sets.replay (Sets.ffree env (BitVec.add ip 2#64) c (b.extractLsb' 6 2)
      (b.extractLsb' 3 3) (b.extractLsb' 0 3) 0xdd) op d next k ?_
    intro z v
    change (Decode_Legacy_0 ip c).run _ = _
    rw [decodeLegacy0_run_of_opcodeDD _ _ _ _ op.legacy.1.1.2.1 (op.read z v) (d.mode.after v j)]
    exact congrArg some (decodeLegacy0OpcodeDD_run_of_r0_register _ _ ip c b md reg
      (d.mode.after v k) (features env _) (read z v))
  · refine Sets.replay (Sets.ffreep env (BitVec.add ip 2#64) c (b.extractLsb' 6 2)
      (b.extractLsb' 3 3) (b.extractLsb' 0 3) 0xdf) op d next k ?_
    intro z v
    change (Decode_Legacy_0 ip c).run _ = _
    rw [decodeLegacy0_run_of_opcodeDF _ _ _ _ op.legacy.1.1.2.1 (op.read z v) (d.mode.after v j)]
    exact congrArg some (decodeLegacy0OpcodeDF_run_of_r0_register _ _ ip c b md reg
      (d.mode.after v k) (features env _) (read z v))

end Kernel.Proofs.Direct.UserInstr.Fx
