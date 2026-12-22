import Kernel.Proofs.UserInstrX87OddD9UnaryReplay
import Kernel.Proofs.UserInstrX87OddD9BinaryForms

namespace Kernel.Proofs.Direct.UserInstr.X87Odd
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open Fx
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

def d9RemainderSqrtOrScale (b : BitVec 8) : Prop :=
  b.extractLsb' 6 2 = 3#2 ∧
    ((b.extractLsb' 3 3 = 6#3 ∧ b.extractLsb' 0 3 = 5#3) ∨
      (b.extractLsb' 3 3 = 7#3 ∧ (b.extractLsb' 0 3 = 0#3 ∨ b.extractLsb' 0 3 = 2#3 ∨
        b.extractLsb' 0 3 = 5#3)))

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j k : Nat} {b : BitVec 8} {keep : Bool}

set_option hygiene false in
local macro "d9_partial" form:term:max sel:term:max : tactic => `(tactic| (
  have next := Canonical.next (op.low d) (k := 2) (by decide)
  have env := d.hardware.machine.env
  refine PSets.replay $form op d next k ?_
  intro z v
  change (Decode_Legacy_0 ip c).run _ = _
  rw [decodeLegacy0_run_of_opcodeD9 _ _ _ _ op.legacy.1.1.2.1 (op.read z v) (d.mode.after v j)]
  exact $sel (d.mode.after v k) (features env _) (read z v)))

theorem d9ReplayThroughBinary (read : ModByte i s ip j k b) (op : Opcode i s false c ip 0xd9 n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (hb : ¬ d9RemainderSqrtOrScale b) :
    PathReplay i s := by
  by_cases hp : d9BinaryRemainderSqrtOrScale b
  · obtain ⟨md,⟨reg,r|r|r⟩ | ⟨reg,r|r|r|r⟩⟩ := hp
    · d9_partial (PSets.fyl2x d env (BitVec.add ip 2#64) c (b.extractLsb' 6 2)
        (b.extractLsb' 3 3) (b.extractLsb' 0 3) 0xD9)
        (decodeLegacy0OpcodeD9_run_of_r6_rm1_register _ _ ip c b md reg r)
    · d9_partial (PSets.fpatan d env (BitVec.add ip 2#64) c (b.extractLsb' 6 2)
        (b.extractLsb' 3 3) (b.extractLsb' 0 3) 0xD9)
        (decodeLegacy0OpcodeD9_run_of_r6_rm3_register _ _ ip c b md reg r)
    · exact (hb ⟨md,Or.inl ⟨reg,r⟩⟩).elim
    · exact (hb ⟨md,Or.inr ⟨reg,Or.inl r⟩⟩).elim
    · d9_partial (PSets.fyl2xp1 d env (BitVec.add ip 2#64) c (b.extractLsb' 6 2)
        (b.extractLsb' 3 3) (b.extractLsb' 0 3) 0xD9)
        (decodeLegacy0OpcodeD9_run_of_r7_rm1_register _ _ ip c b md reg r)
    · exact (hb ⟨md,Or.inr ⟨reg,Or.inr (Or.inl r)⟩⟩).elim
    · exact (hb ⟨md,Or.inr ⟨reg,Or.inr (Or.inr r)⟩⟩).elim
  · exact d9ReplayThroughUnary read op d extra hp

end Kernel.Proofs.Direct.UserInstr.X87Odd
