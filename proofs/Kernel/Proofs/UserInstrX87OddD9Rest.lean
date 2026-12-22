import Kernel.Proofs.UserInstrX87OddD9Register
import Kernel.Proofs.UserInstrX87OddD9Reserved
import Kernel.Proofs.UserInstrX87OddD9Memory
import Kernel.Proofs.FxStateUserInstrControl
import Kernel.Proofs.FxStateUserInstrLoad
import Kernel.Proofs.UserInstrGroupTwoCore

namespace Kernel.Proofs.Direct.UserInstr.X87Odd
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open Fx
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

def d9Transcendental (b : BitVec 8) : Prop :=
  b.extractLsb' 6 2 = 3#2 ∧
    ((b.extractLsb' 3 3 = 6#3 ∧ b.extractLsb' 0 3 ≠ 6#3 ∧ b.extractLsb' 0 3 ≠ 7#3) ∨
      b.extractLsb' 3 3 = 7#3)

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j k : Nat} {b : BitVec 8} {keep : Bool}

set_option hygiene false in
local macro "d9_reg" form:term:max sel:term:max : tactic => `(tactic| (
  have next := Canonical.next (op.low d) (k := 2) (by decide)
  have env := d.hardware.machine.env
  refine Sets.replay $form op d next k ?_
  intro z v
  change (Decode_Legacy_0 ip c).run _ = _
  rw [decodeLegacy0_run_of_opcodeD9 _ _ _ _ op.legacy.1.1.2.1 (op.read z v) (d.mode.after v j)]
  exact $sel (d.mode.after v k) (features env _) (read z v)))

theorem d9Byte (read : ModByte i s ip j k b) (op : Opcode i s false c ip 0xd9 n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (hb : ¬ d9Transcendental b) :
    PathReplay i s := by
  by_cases md : b.extractLsb' 6 2 = 3#2
  · rcases GroupTwo.regCases (b.extractLsb' 3 3) with h|h|h|h|h|h|h|h
    · exact read.fld op d md h
    · d9_reg (Sets.fxchD9 env (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3)
        (b.extractLsb' 0 3) 0xD9) (decodeLegacy0OpcodeD9_run_of_r1_register _ _ ip c b md h)
    · by_cases rm : b.extractLsb' 0 3 = 0#3
      · exact read.stack op d md (Or.inl ⟨h,rm⟩)
      · exact d9Reserved read op d (Or.inr ⟨md,Or.inl ⟨h,rm⟩⟩)
    · d9_reg (Sets.fstpnce env (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3)
        (b.extractLsb' 0 3) 0xD9) (decodeLegacy0OpcodeD9_run_of_r3_register _ _ ip c b md h)
    · rcases GroupTwo.regCases (b.extractLsb' 0 3) with r|r|r|r|r|r|r|r
      · d9_reg (Sets.fchs env (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3)
          (b.extractLsb' 0 3) 0xD9) (decodeLegacy0OpcodeD9_run_of_r4_rm0_register _ _ ip c b md h r)
      · d9_reg (Sets.fabs env (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3)
          (b.extractLsb' 0 3) 0xD9) (decodeLegacy0OpcodeD9_run_of_r4_rm1_register _ _ ip c b md h r)
      · exact d9Reserved read op d (Or.inr ⟨md,Or.inr (Or.inl ⟨h,Or.inl r⟩)⟩)
      · exact d9Reserved read op d (Or.inr ⟨md,Or.inr (Or.inl ⟨h,Or.inr (Or.inl r)⟩)⟩)
      · d9_reg (Sets.ftst env (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3)
          (b.extractLsb' 0 3) 0xD9) (decodeLegacy0OpcodeD9_run_of_r4_rm4_register _ _ ip c b md h r)
      · d9_reg (Sets.fxam env (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3)
          (b.extractLsb' 0 3) 0xD9) (decodeLegacy0OpcodeD9_run_of_r4_rm5_register _ _ ip c b md h r)
      · exact d9Reserved read op d (Or.inr ⟨md,Or.inr (Or.inl ⟨h,Or.inr (Or.inr (Or.inl r))⟩)⟩)
      · exact d9Reserved read op d (Or.inr ⟨md,Or.inr (Or.inl ⟨h,Or.inr (Or.inr (Or.inr r))⟩)⟩)
    · rcases GroupTwo.regCases (b.extractLsb' 0 3) with r|r|r|r|r|r|r|r
      · d9_reg (Sets.fldConst env (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3)
          (b.extractLsb' 0 3) 0xD9 0) (decodeLegacy0OpcodeD9_run_of_r5_rm0_register _ _ ip c b md h r)
      · d9_reg (Sets.fldConst env (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3)
          (b.extractLsb' 0 3) 0xD9 1) (decodeLegacy0OpcodeD9_run_of_r5_rm1_register _ _ ip c b md h r)
      · d9_reg (Sets.fldConst env (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3)
          (b.extractLsb' 0 3) 0xD9 2) (decodeLegacy0OpcodeD9_run_of_r5_rm2_register _ _ ip c b md h r)
      · d9_reg (Sets.fldConst env (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3)
          (b.extractLsb' 0 3) 0xD9 3) (decodeLegacy0OpcodeD9_run_of_r5_rm3_register _ _ ip c b md h r)
      · d9_reg (Sets.fldConst env (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3)
          (b.extractLsb' 0 3) 0xD9 4) (decodeLegacy0OpcodeD9_run_of_r5_rm4_register _ _ ip c b md h r)
      · d9_reg (Sets.fldConst env (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3)
          (b.extractLsb' 0 3) 0xD9 5) (decodeLegacy0OpcodeD9_run_of_r5_rm5_register _ _ ip c b md h r)
      · d9_reg (Sets.fldConst env (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3)
          (b.extractLsb' 0 3) 0xD9 6) (decodeLegacy0OpcodeD9_run_of_r5_rm6_register _ _ ip c b md h r)
      · exact d9Reserved read op d (Or.inr ⟨md,Or.inr (Or.inr ⟨h,r⟩)⟩)
    · by_cases r6 : b.extractLsb' 0 3 = 6#3
      · exact read.stack op d md (Or.inr ⟨h,Or.inl r6⟩)
      by_cases r7 : b.extractLsb' 0 3 = 7#3
      · exact read.stack op d md (Or.inr ⟨h,Or.inr r7⟩)
      exact (hb ⟨md,Or.inl ⟨h,r6,r7⟩⟩).elim
    · exact (hb ⟨md,Or.inr h⟩).elim
  · rcases GroupTwo.regCases (b.extractLsb' 3 3) with h|h|h|h|h|h|h|h
    · exact d9Fld32 read op d extra md h
    · exact d9Reserved read op d (Or.inl ⟨md,h⟩)
    · exact d9FstAny read op d extra md (Or.inl h)
    · exact d9FstAny read op d extra md (Or.inr h)
    · exact d9Fldenv read op d extra md h
    · exact d9Fldcw read op d extra md h
    · exact d9Fnstenv read op d extra md h
    · exact d9Fnstcw read op d extra md h

end Kernel.Proofs.Direct.UserInstr.X87Odd
