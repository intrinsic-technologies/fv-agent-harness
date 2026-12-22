import Kernel.Proofs.UserInstrX87OddDDRegister
import Kernel.Proofs.UserInstrX87OddDDReserved
import X86Proofs.Step.Decode.Legacy0OpcodeDF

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

theorem Sets.fxchDF (env : Walk.PlatformControls inst) (ip : Addr) (c : Instruction_Context)
    (m : BitVec 2) (r b : BitVec 3) (op : BitVec 8) :
    Sets ip (Instructions.FXCH_ST0_X87_DFC1 ip c m r b op) := by
  unfold Instructions.FXCH_ST0_X87_DFC1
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

set_option hygiene false in
local macro "fstp_body" : tactic => `(tactic| (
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
    x87_reg_tail))

theorem Sets.fstpDFD0 (env : Walk.PlatformControls inst) (ip : Addr) (c : Instruction_Context)
    (m : BitVec 2) (r b : BitVec 3) (op : BitVec 8) :
    Sets ip (Instructions.FSTP_X87_ST0_DFD0 ip c m r b op) := by
  unfold Instructions.FSTP_X87_ST0_DFD0
  fstp_body

theorem Sets.fstpDFD1 (env : Walk.PlatformControls inst) (ip : Addr) (c : Instruction_Context)
    (m : BitVec 2) (r b : BitVec 3) (op : BitVec 8) :
    Sets ip (Instructions.FSTP_X87_ST0_DFD1 ip c m r b op) := by
  unfold Instructions.FSTP_X87_ST0_DFD1
  fstp_body

omit inst in
theorem Uniform.axWrite (v : BitVec 16) : Uniform (AX_write v : Action Unit) :=
  Uniform.effect (fun s => axWrite_run s v) (fun _ => ⟨rfl,rfl,.refl _,id⟩) (fun _ _ => rfl)

omit inst in
theorem Uniform.fnstswAx : Uniform (Instructions.Operations.FNSTSW true) := by
  unfold Instructions.Operations.FNSTSW FP87_Status.setC0 FP87_Status.setC1 FP87_Status.setC2
    FP87_Status.setC3
  simp only [↓reduceIte]
  repeat' first
  | (with_reducible refine Uniform.getThen _ (fun _ _ => ?_) (fun _ => ?_)); rfl
  | with_reducible refine Uniform.bind ?_ (fun _ => ?_)
  | with_reducible exact Uniform.pure _
  | with_reducible exact Uniform.fswBit _ _
  | with_reducible exact Uniform.unspecified 1 (by decide)
  | exact Uniform.lift rfl

omit inst in
theorem Sets.fnstswAx (ip : Addr) (c : Instruction_Context) :
    Sets ip (Instructions.FNSTSW_AX ip c) := by
  unfold Instructions.FNSTSW_AX
  apply Sets.guard c
  exact (Sets.next ip).thenUniform (fun _ => Uniform.fnstswAx.bind (fun r => Uniform.axWrite r))

def dfUndefined (b : BitVec 8) : Prop :=
  b.extractLsb' 6 2 = 3#2 ∧
    (b.extractLsb' 3 3 = 7#3 ∨ (b.extractLsb' 3 3 = 4#3 ∧ b.extractLsb' 0 3 ≠ 0#3))

omit inst in
theorem df_zero (c : Instruction_Context) (b : BitVec 8)
    (bad : dfUndefined b ∨ (b.extractLsb' 6 2 ≠ 3#2 ∧ b.extractLsb' 3 3 = 1#3)) :
    Select_Legacy_0_Opcode_DF c true b = .ok 0 := by
  have r : ∀ v : BitVec 3, v ≠ 0#3 →
      v = 1#3 ∨ v = 2#3 ∨ v = 3#3 ∨ v = 4#3 ∨ v = 5#3 ∨ v = 6#3 ∨ v = 7#3 := by decide
  rcases bad with ⟨md,reg|⟨reg,rm⟩⟩ | ⟨md,reg⟩
  · simp [Select_Legacy_0_Opcode_DF,x86_runtime,pure,Except.pure,md,reg,HAnd.hAnd,AndOp.and,
      strictAnd]
  · rcases r _ rm with h|h|h|h|h|h|h <;>
      simp [Select_Legacy_0_Opcode_DF,x86_runtime,pure,Except.pure,md,reg,h,HAnd.hAnd,AndOp.and,
        strictAnd]
  · simp [Select_Legacy_0_Opcode_DF,x86_runtime,pure,Except.pure,md,reg,HAnd.hAnd,AndOp.and,
      strictAnd]

theorem df_undefined (s t : BusCpu) (ip : Addr) (c : Instruction_Context)
    (b : BitVec 8) (bad : dfUndefined b)
    (mode : In64BitMode t) (feat : DecoderFeatures t)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t)) :
    (Decode_Legacy_0_Opcode_DF ip c 0xdf).run s = (.error Prefix.ud,t) := by
  unfold Decode_Legacy_0_Opcode_DF
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _ (s := s) rfl).trans ?_
  refine (specM_bind_run _ _ read).trans ?_
  decoder_select t mode feat [] (df_zero c b (.inl bad))
  simp only [Int.reduceBEq,Bool.false_eq_true,↓reduceIte]
  obtain ⟨md,reg|⟨reg,rm⟩⟩ := bad
  · simp [x86_runtime,md,reg,HAnd.hAnd,AndOp.and,strictAnd]
    repeat' first | rfl | refine (specM_bind_run _ _ mode).trans ?_
  · have r : ∀ v : BitVec 3, v ≠ 0#3 →
        v = 1#3 ∨ v = 2#3 ∨ v = 3#3 ∨ v = 4#3 ∨ v = 5#3 ∨ v = 6#3 ∨ v = 7#3 := by decide
    rcases r _ rm with h|h|h|h|h|h|h <;>
      simp [x86_runtime,md,reg,h,HAnd.hAnd,AndOp.and,strictAnd] <;>
      repeat' first | rfl | refine (specM_bind_run _ _ mode).trans ?_

def dfTail (ip : Addr) (c : Instruction_Context) (b : BitVec 8) : Prefix.SM Unit := do
  Fault_Legacy_0_Opcode_DF_CPUID ip c b
  Unimplemented_Feature "unselected instruction form" false true

theorem df_unselected (s t : BusCpu) (ip : Addr) (c : Instruction_Context)
    (b : BitVec 8) (md : b.extractLsb' 6 2 ≠ 3#2) (reg : b.extractLsb' 3 3 = 1#3)
    (mode : In64BitMode t) (feat : DecoderFeatures t)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t)) :
    (Decode_Legacy_0_Opcode_DF ip c 0xdf).run s = (dfTail ip c b).run t := by
  unfold Decode_Legacy_0_Opcode_DF
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _ (s := s) rfl).trans ?_
  refine (specM_bind_run _ _ read).trans ?_
  decoder_select t mode feat [] (df_zero c b (.inr ⟨md,reg⟩))
  simp only [Int.reduceBEq,Bool.false_eq_true,↓reduceIte]
  simp [x86_runtime,reg,HAnd.hAnd,AndOp.and,strictAnd]
  repeat refine (specM_bind_run _ _ mode).trans ?_
  rfl

variable {i : Fin 16} {s : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j k : Nat} {b : BitVec 8} {keep : Bool}

theorem dfStops (env : Walk.PlatformControls inst) (mode : Prefix.Mode s)
    (mem : Prefix.Bytes i s) (ip : Addr) (c : Instruction_Context) (b : BitVec 8) :
    Prefix.Stops i s k "unimplemented feature: unselected instruction form" (dfTail ip c b) := by
  unfold dfTail Fault_Legacy_0_Opcode_DF_CPUID
  stops_ud "unimplemented feature: unselected instruction form"

theorem dfReserved (read : ModByte i s ip j k b) (op : Opcode i s false c ip 0xdf n j keep)
    (d : DecoderState inst i s)
    (bad : dfUndefined b ∨ (b.extractLsb' 6 2 ≠ 3#2 ∧ b.extractLsb' 3 3 = 1#3)) :
    PathReplay i s := by
  rcases bad with bad | ⟨md,reg⟩
  · refine op.locked d k ?_
    intro z v
    change (Decode_Legacy_0 ip c).run _ = _
    rw [decodeLegacy0_run_of_opcodeDF _ _ _ _ op.legacy.1.1.2.1 (op.read z v) (d.mode.after v j)]
    exact congrArg some (df_undefined _ _ ip c b bad (d.mode.after v k)
      (features d.hardware.machine.env _) (read z v))
  · refine (op.stopsTotal d.ready (msg := "unimplemented feature: unselected instruction form")
      (by decide +kernel) (dfStops (k := k) d.hardware.machine.env d.mode d.bytes ip c b) fun z v => ?_).path
    change (Decode_Legacy_0 ip c).run _ = _
    rw [decodeLegacy0_run_of_opcodeDF _ _ _ _ op.legacy.1.1.2.1 (op.read z v) (d.mode.after v j)]
    exact congrArg some (df_unselected _ _ ip c b md reg (d.mode.after v k)
      (features d.hardware.machine.env _) (read z v))

set_option hygiene false in
local macro "df_reg" form:term:max sel:term:max : tactic => `(tactic| (
  have next := Canonical.next (op.low d) (k := 2) (by decide)
  have env := d.hardware.machine.env
  refine Sets.replay $form op d next k ?_
  intro z v
  change (Decode_Legacy_0 ip c).run _ = _
  rw [decodeLegacy0_run_of_opcodeDF _ _ _ _ op.legacy.1.1.2.1 (op.read z v) (d.mode.after v j)]
  exact congrArg some ($sel (d.mode.after v k) (features env _) (read z v))))

theorem dfFxch (read : ModByte i s ip j k b) (op : Opcode i s false c ip 0xdf n j keep)
    (d : DecoderState inst i s) (md : b.extractLsb' 6 2 = 3#2) (reg : b.extractLsb' 3 3 = 1#3) :
    PathReplay i s := by
  df_reg (Sets.fxchDF env (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3)
    (b.extractLsb' 0 3) 0xDF) (decodeLegacy0OpcodeDF_run_of_r1_register _ _ ip c b md reg)

theorem dfFstp (read : ModByte i s ip j k b) (op : Opcode i s false c ip 0xdf n j keep)
    (d : DecoderState inst i s) (md : b.extractLsb' 6 2 = 3#2)
    (reg : b.extractLsb' 3 3 = 2#3 ∨ b.extractLsb' 3 3 = 3#3) : PathReplay i s := by
  rcases reg with reg | reg
  · df_reg (Sets.fstpDFD0 env (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3)
      (b.extractLsb' 0 3) 0xDF) (decodeLegacy0OpcodeDF_run_of_r2_register _ _ ip c b md reg)
  · df_reg (Sets.fstpDFD1 env (BitVec.add ip 2#64) c (b.extractLsb' 6 2) (b.extractLsb' 3 3)
      (b.extractLsb' 0 3) 0xDF) (decodeLegacy0OpcodeDF_run_of_r3_register _ _ ip c b md reg)

theorem dfFnstswAx (read : ModByte i s ip j k b) (op : Opcode i s false c ip 0xdf n j keep)
    (d : DecoderState inst i s) (md : b.extractLsb' 6 2 = 3#2) (reg : b.extractLsb' 3 3 = 4#3)
    (rm : b.extractLsb' 0 3 = 0#3) : PathReplay i s := by
  df_reg (Sets.fnstswAx (BitVec.add ip 2#64) c)
    (decodeLegacy0OpcodeDF_run_of_r4_rm0_register _ _ ip c b md reg rm)

end Kernel.Proofs.Direct.UserInstr.X87Odd
