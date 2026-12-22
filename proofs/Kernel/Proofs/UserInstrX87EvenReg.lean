import Kernel.Proofs.UserInstrX87EvenOps
import Kernel.Proofs.FxStateUserInstrComDecode
import Kernel.Proofs.UserInstrImmByte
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
set_option pp.structureInstances false

private theorem x87EvenDeZero (c : Instruction_Context) (b : BitVec 8)
    (md : b.extractLsb' 6 2 = 3) (reg : b.extractLsb' 3 3 = 3) (rm : b.extractLsb' 0 3 ≠ 1) :
    Select_Legacy_0_Opcode_DE c true b = .ok 0 := by
  have low : (b.extractLsb' 0 3 == 1#3) = false := by simp; exact rm
  simp [Select_Legacy_0_Opcode_DE,x86_runtime,pure,Except.pure,md,reg,low,HAnd.hAnd,AndOp.and,
    strictAnd]

variable [inst : Bindings]

private theorem x87EvenDeInvalid (s t : BusCpu) (ip : Addr) (c : Instruction_Context)
    (b : BitVec 8) (md : b.extractLsb' 6 2 = 3) (reg : b.extractLsb' 3 3 = 3)
    (rm : b.extractLsb' 0 3 ≠ 1)
    (mode : In64BitMode t) (feat : DecoderFeatures t)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t)) :
    (Decode_Legacy_0_Opcode_DE ip c 0xde).run s = (.error Prefix.ud,t) := by
  unfold Decode_Legacy_0_Opcode_DE
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _ (s := s) rfl).trans ?_
  refine (specM_bind_run _ _ read).trans ?_
  decoder_select t mode feat [] (x87EvenDeZero c b md reg rm)
  simp only [Int.reduceBEq,Bool.false_eq_true,↓reduceIte]
  have low : ∀ r : BitVec 3, r ≠ 1 → r = 0 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by
    decide
  rcases low _ rm with rm|rm|rm|rm|rm|rm|rm <;>
    simp [x86_runtime,md,reg,rm,HAnd.hAnd,AndOp.and,strictAnd]
  all_goals repeat' first | rfl | refine (specM_bind_run _ _ mode).trans ?_

variable {i : Fin 16} {s : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j k : Nat} {b : BitVec 8} {keep : Bool}

set_option hygiene false in
local macro "x87_even_reg" dispatch:ident sel:ident form:ident opc:num : tactic => `(tactic| (
  refine Sets.replay ($form (env := env) (ip := BitVec.add ip 2#64) (c := c)
    (m := b.extractLsb' 6 2) (r := b.extractLsb' 3 3) (b := b.extractLsb' 0 3) (op := $opc))
    op d next k ?_
  intro z v
  change (Decode_Legacy_0 ip c).run _ = _
  rw [$dispatch _ _ _ _ op.legacy.1.1.2.1 (op.read z v) (d.mode.after v j)]
  exact congrArg some ($sel _ _ ip c b md reg (d.mode.after v k) (features env _) (read z v))))

omit inst in
theorem x87EvenRegs3 (r : BitVec 3) :
    r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by
  revert r
  decide

theorem ModByte.x87EvenD8Register (read : ModByte i s ip j k b)
    (op : Opcode i s false c ip 0xd8 n j keep) (d : DecoderState inst i s)
    (md : b.extractLsb' 6 2 = 3) : PathReplay i s := by
  have next := Canonical.next (op.low d) (k := 2) (by decide)
  have env := d.hardware.machine.env
  rcases x87EvenRegs3 (b.extractLsb' 3 3) with reg|reg|reg|reg|reg|reg|reg|reg
  · x87_even_reg decodeLegacy0_run_of_opcodeD8 decodeLegacy0OpcodeD8_run_of_r0_register
      X87Even.setsFaddSt0 0xd8
  · x87_even_reg decodeLegacy0_run_of_opcodeD8 decodeLegacy0OpcodeD8_run_of_r1_register
      X87Even.setsFmulSt0 0xd8
  · exact read.com op d md (.inl ⟨.inl rfl,.inl reg⟩)
  · exact read.com op d md (.inl ⟨.inl rfl,.inr reg⟩)
  · x87_even_reg decodeLegacy0_run_of_opcodeD8 decodeLegacy0OpcodeD8_run_of_r4_register
      X87Even.setsFsubSt0 0xd8
  · x87_even_reg decodeLegacy0_run_of_opcodeD8 decodeLegacy0OpcodeD8_run_of_r5_register
      X87Even.setsFsubrSt0 0xd8
  · x87_even_reg decodeLegacy0_run_of_opcodeD8 decodeLegacy0OpcodeD8_run_of_r6_register
      X87Even.setsFdivSt0 0xd8
  · x87_even_reg decodeLegacy0_run_of_opcodeD8 decodeLegacy0OpcodeD8_run_of_r7_register
      X87Even.setsFdivrSt0 0xd8

theorem ModByte.x87EvenDCRegister (read : ModByte i s ip j k b)
    (op : Opcode i s false c ip 0xdc n j keep) (d : DecoderState inst i s)
    (md : b.extractLsb' 6 2 = 3) : PathReplay i s := by
  have next := Canonical.next (op.low d) (k := 2) (by decide)
  have env := d.hardware.machine.env
  rcases x87EvenRegs3 (b.extractLsb' 3 3) with reg|reg|reg|reg|reg|reg|reg|reg
  · x87_even_reg decodeLegacy0_run_of_opcodeDC decodeLegacy0OpcodeDC_run_of_r0_register
      X87Even.setsFaddSti 0xdc
  · x87_even_reg decodeLegacy0_run_of_opcodeDC decodeLegacy0OpcodeDC_run_of_r1_register
      X87Even.setsFmulSti 0xdc
  · exact read.com op d md (.inl ⟨.inr rfl,.inl reg⟩)
  · exact read.com op d md (.inl ⟨.inr rfl,.inr reg⟩)
  · x87_even_reg decodeLegacy0_run_of_opcodeDC decodeLegacy0OpcodeDC_run_of_r4_register
      X87Even.setsFsubrSti 0xdc
  · x87_even_reg decodeLegacy0_run_of_opcodeDC decodeLegacy0OpcodeDC_run_of_r5_register
      X87Even.setsFsubSti 0xdc
  · x87_even_reg decodeLegacy0_run_of_opcodeDC decodeLegacy0OpcodeDC_run_of_r6_register
      X87Even.setsFdivrSti 0xdc
  · x87_even_reg decodeLegacy0_run_of_opcodeDC decodeLegacy0OpcodeDC_run_of_r7_register
      X87Even.setsFdivSti 0xdc

theorem ModByte.x87EvenDERegister (read : ModByte i s ip j k b)
    (op : Opcode i s false c ip 0xde n j keep) (d : DecoderState inst i s)
    (md : b.extractLsb' 6 2 = 3) : PathReplay i s := by
  have next := Canonical.next (op.low d) (k := 2) (by decide)
  have env := d.hardware.machine.env
  rcases x87EvenRegs3 (b.extractLsb' 3 3) with reg|reg|reg|reg|reg|reg|reg|reg
  · x87_even_reg decodeLegacy0_run_of_opcodeDE decodeLegacy0OpcodeDE_run_of_r0_register
      X87Even.setsFaddp 0xde
  · x87_even_reg decodeLegacy0_run_of_opcodeDE decodeLegacy0OpcodeDE_run_of_r1_register
      X87Even.setsFmulp 0xde
  · exact read.com op d md (.inr (.inr ⟨rfl,reg⟩))
  · by_cases low : b.extractLsb' 0 3 = 1
    · exact read.compp op d md low (.inr ⟨rfl,reg⟩)
    · refine op.locked d k ?_
      intro z v
      change (Decode_Legacy_0 ip c).run _ = _
      rw [decodeLegacy0_run_of_opcodeDE _ _ _ _ op.legacy.1.1.2.1 (op.read z v) (d.mode.after v j)]
      exact congrArg some (x87EvenDeInvalid _ _ ip c b md reg low (d.mode.after v k)
        (features env _) (read z v))
  · x87_even_reg decodeLegacy0_run_of_opcodeDE decodeLegacy0OpcodeDE_run_of_r4_register
      X87Even.setsFsubrp 0xde
  · x87_even_reg decodeLegacy0_run_of_opcodeDE decodeLegacy0OpcodeDE_run_of_r5_register
      X87Even.setsFsubp 0xde
  · x87_even_reg decodeLegacy0_run_of_opcodeDE decodeLegacy0OpcodeDE_run_of_r6_register
      X87Even.setsFdivrp 0xde
  · x87_even_reg decodeLegacy0_run_of_opcodeDE decodeLegacy0OpcodeDE_run_of_r7_register
      X87Even.setsFdivp 0xde

end Kernel.Proofs.Direct.UserInstr.Fx
