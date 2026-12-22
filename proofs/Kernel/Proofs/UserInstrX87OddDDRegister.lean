import Kernel.Proofs.UserInstrX87OddDBMemory
import Kernel.Proofs.FxStateUserInstrControl
import Kernel.Proofs.FxStateUserInstrComDecode
import X86Proofs.Step.Decode.Legacy0OpcodeDD

namespace Kernel.Proofs.Direct.UserInstr.X87Odd
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open Fx
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

set_option hygiene false in
local macro "x87_reg_tail" : tactic => `(tactic| (
  (try unfold FP87_Status.setSF)
  (try unfold FP87_Status.setC0)
  (try unfold FP87_Status.setC1)
  (try unfold FP87_Status.setC2)
  (try unfold FP87_Status.setC3)
  repeat' first
  | with_reducible exact Uniform.recordAny env _ _
  | with_reducible refine Uniform.bind ?_ (fun _ => ?_)
  | with_reducible exact Uniform.pure _
  | with_reducible exact Uniform.pop
  | with_reducible exact Uniform.fswBit _ _
  | with_reducible exact Uniform.process _
  | with_reducible exact Uniform.unspecified 1 (by decide)
  | with_reducible exact Uniform.writeSTi 0 (by decide) _
  | with_reducible exact Uniform.writeSTi _ (unsigned_range _ rfl) _))

variable [inst : Bindings]

theorem Uniform.recordAny (env : Walk.PlatformControls inst) (op mr : BitVec 8) :
    Uniform (do
      FP87.Update_Instruction_Info op mr false (← Null_Segment (← get).DS) (← Std.Bits.Zero 64) :
        Action Unit) :=
  Uniform.record env op mr

theorem Sets.fstReg (env : Walk.PlatformControls inst) (ip : Addr) (c : Instruction_Context)
    (m : BitVec 2) (r b : BitVec 3) (op : BitVec 8) :
    Sets ip (Instructions.FST_X87_ST0 ip c m r b op) := by
  unfold Instructions.FST_X87_ST0
  apply Sets.guard c
  refine Uniform.checkPending.thenSets (fun _ => ?_)
  refine (Uniform.readSTi 0 (by decide)).thenSets (fun src => ?_)
  refine (Sets.next ip).thenUniform (fun _ => ?_)
  refine (Uniform.fst src).bind ?_
  rintro ⟨result,wr,status⟩
  cases wr
  · simp only [↓reduceIte,Bool.false_eq_true]
    x87_reg_tail
  · simp only [↓reduceIte]
    x87_reg_tail

theorem Sets.fstpReg (env : Walk.PlatformControls inst) (ip : Addr) (c : Instruction_Context)
    (m : BitVec 2) (r b : BitVec 3) (op : BitVec 8) :
    Sets ip (Instructions.FSTP_X87_ST0 ip c m r b op) := by
  unfold Instructions.FSTP_X87_ST0
  apply Sets.guard c
  refine Uniform.checkPending.thenSets (fun _ => ?_)
  refine (Uniform.readSTi 0 (by decide)).thenSets (fun src => ?_)
  refine (Sets.next ip).thenUniform (fun _ => ?_)
  refine (Uniform.fst src).bind ?_
  rintro ⟨result,wr,status⟩
  cases wr
  · simp only [↓reduceIte,Bool.false_eq_true]
    x87_reg_tail
  · simp only [↓reduceIte]
    x87_reg_tail

omit inst in
theorem Uniform.fxch (x y : BitVec 80) (i : BitVec 3) :
    Uniform (Instructions.Operations.FXCH x y i) := by
  unfold Instructions.Operations.FXCH FP87_Status.setC0 FP87_Status.setC1 FP87_Status.setC2
    FP87_Status.setC3 FP87_Status.setSF
  repeat' first
  | with_reducible refine Uniform.bind ?_ (fun _ => ?_)
  | with_reducible refine Uniform.ite _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible exact Uniform.pure _
  | with_reducible exact Uniform.fswBit _ _
  | with_reducible exact Uniform.process _
  | with_reducible exact Uniform.unspecified 1 (by decide)
  | with_reducible exact Uniform.indefinite
  | with_reducible exact Uniform.unmasked _
  | with_reducible exact Uniform.zeroOk (by decide)
  | exact Uniform.empty 0 (by decide)
  | exact Uniform.empty _ (unsigned_range _ rfl)

theorem Sets.fxchDD (env : Walk.PlatformControls inst) (ip : Addr) (c : Instruction_Context)
    (m : BitVec 2) (r b : BitVec 3) (op : BitVec 8) :
    Sets ip (Instructions.FXCH_ST0_X87_DDC1 ip c m r b op) := by
  unfold Instructions.FXCH_ST0_X87_DDC1
  apply Sets.guard c
  refine Uniform.checkPending.thenSets (fun _ => ?_)
  refine (Uniform.st 0 (by decide)).thenSets (fun x => ?_)
  refine (Uniform.st _ (unsigned_range b rfl).2).thenSets (fun y => ?_)
  refine (Sets.next ip).thenUniform (fun _ => ?_)
  refine (Uniform.fxch x y _).bind ?_
  rintro ⟨r1,r2,wr⟩
  cases wr
  · simp only [↓reduceIte,Bool.false_eq_true]
    x87_reg_tail
  · simp only [↓reduceIte]
    x87_reg_tail

variable {i : Fin 16} {s : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j k : Nat} {b : BitVec 8} {keep : Bool}

set_option hygiene false in
local macro "dd_reg" form:ident sel:ident : tactic => `(tactic| (
  have next := Canonical.next (op.low d) (k := 2) (by decide)
  have env := d.hardware.machine.env
  refine Sets.replay ($form env (BitVec.add ip 2#64) c (b.extractLsb' 6 2)
    (b.extractLsb' 3 3) (b.extractLsb' 0 3) 0xDD) op d next k ?_
  intro z v
  change (Decode_Legacy_0 ip c).run _ = _
  rw [decodeLegacy0_run_of_opcodeDD _ _ _ _ op.legacy.1.1.2.1 (op.read z v) (d.mode.after v j)]
  exact congrArg some ($sel _ _ ip c b md reg (d.mode.after v k) (features env _) (read z v))))

theorem ddFxch (read : ModByte i s ip j k b) (op : Opcode i s false c ip 0xdd n j keep)
    (d : DecoderState inst i s) (md : b.extractLsb' 6 2 = 3#2) (reg : b.extractLsb' 3 3 = 1#3) :
    PathReplay i s := by
  dd_reg Sets.fxchDD decodeLegacy0OpcodeDD_run_of_r1_register

theorem ddFst (read : ModByte i s ip j k b) (op : Opcode i s false c ip 0xdd n j keep)
    (d : DecoderState inst i s) (md : b.extractLsb' 6 2 = 3#2) (reg : b.extractLsb' 3 3 = 2#3) :
    PathReplay i s := by
  dd_reg Sets.fstReg decodeLegacy0OpcodeDD_run_of_r2_register

theorem ddFstp (read : ModByte i s ip j k b) (op : Opcode i s false c ip 0xdd n j keep)
    (d : DecoderState inst i s) (md : b.extractLsb' 6 2 = 3#2) (reg : b.extractLsb' 3 3 = 3#3) :
    PathReplay i s := by
  dd_reg Sets.fstpReg decodeLegacy0OpcodeDD_run_of_r3_register

end Kernel.Proofs.Direct.UserInstr.X87Odd
