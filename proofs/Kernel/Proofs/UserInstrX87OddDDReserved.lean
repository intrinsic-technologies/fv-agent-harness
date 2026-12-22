import Kernel.Proofs.FxStateUserInstrDBReserved
import Kernel.Proofs.UserInstrX87OddDDRegister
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

def ddUndefined (b : BitVec 8) : Prop :=
  (b.extractLsb' 6 2 = 3#2 ∧ (b.extractLsb' 3 3 = 6#3 ∨ b.extractLsb' 3 3 = 7#3)) ∨
    (b.extractLsb' 6 2 ≠ 3#2 ∧ b.extractLsb' 3 3 = 5#3)

theorem dd_zero (c : Instruction_Context) (b : BitVec 8)
    (bad : ddUndefined b ∨ (b.extractLsb' 6 2 ≠ 3#2 ∧ b.extractLsb' 3 3 = 1#3)) :
    Select_Legacy_0_Opcode_DD c true b = .ok 0 := by
  rcases bad with (⟨md,reg|reg⟩ | ⟨md,reg⟩) | ⟨md,reg⟩ <;>
    simp [Select_Legacy_0_Opcode_DD,x86_runtime,pure,Except.pure,md,reg,HAnd.hAnd,AndOp.and,
      strictAnd]

variable [inst : Bindings]

theorem dd_undefined (s t : BusCpu) (ip : Addr) (c : Instruction_Context)
    (b : BitVec 8) (bad : ddUndefined b)
    (mode : In64BitMode t) (feat : DecoderFeatures t)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t)) :
    (Decode_Legacy_0_Opcode_DD ip c 0xdd).run s = (.error Prefix.ud,t) := by
  unfold Decode_Legacy_0_Opcode_DD
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _ (s := s) rfl).trans ?_
  refine (specM_bind_run _ _ read).trans ?_
  decoder_select t mode feat [] (dd_zero c b (.inl bad))
  simp only [Int.reduceBEq,Bool.false_eq_true,↓reduceIte]
  have bit : ∀ v : BitVec 1, v = 0#1 ∨ v = 1#1 := by decide
  rcases bad with ⟨md,reg|reg⟩ | ⟨md,reg⟩
  · rcases bit c.rex_w with w|w <;> cases o : c.osz_prefix_present <;>
      simp [x86_runtime,md,reg,w,HAnd.hAnd,AndOp.and,strictAnd] <;>
      repeat' first | rfl | refine (specM_bind_run _ _ mode).trans ?_
  all_goals
    simp [x86_runtime,md,reg,HAnd.hAnd,AndOp.and,strictAnd]
    repeat' first | rfl | refine (specM_bind_run _ _ mode).trans ?_

def ddTail (ip : Addr) (c : Instruction_Context) (b : BitVec 8) : Prefix.SM Unit := do
  Fault_Legacy_0_Opcode_DD_CPUID ip c b
  Unimplemented_Feature "unselected instruction form" false true

theorem dd_unselected (s t : BusCpu) (ip : Addr) (c : Instruction_Context)
    (b : BitVec 8) (md : b.extractLsb' 6 2 ≠ 3#2) (reg : b.extractLsb' 3 3 = 1#3)
    (mode : In64BitMode t) (feat : DecoderFeatures t)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t)) :
    (Decode_Legacy_0_Opcode_DD ip c 0xdd).run s = (ddTail ip c b).run t := by
  unfold Decode_Legacy_0_Opcode_DD
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _ (s := s) rfl).trans ?_
  refine (specM_bind_run _ _ read).trans ?_
  decoder_select t mode feat [] (dd_zero c b (.inr ⟨md,reg⟩))
  simp only [Int.reduceBEq,Bool.false_eq_true,↓reduceIte]
  simp [x86_runtime,reg,HAnd.hAnd,AndOp.and,strictAnd]
  repeat refine (specM_bind_run _ _ mode).trans ?_
  rfl

variable {i : Fin 16} {s : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j k : Nat} {b : BitVec 8} {keep : Bool}

theorem ddStops (env : Walk.PlatformControls inst) (mode : Prefix.Mode s)
    (mem : Prefix.Bytes i s) (ip : Addr) (c : Instruction_Context) (b : BitVec 8) :
    Prefix.Stops i s k "unimplemented feature: unselected instruction form" (ddTail ip c b) := by
  unfold ddTail Fault_Legacy_0_Opcode_DD_CPUID
  stops_ud "unimplemented feature: unselected instruction form"

theorem ddReserved (read : ModByte i s ip j k b) (op : Opcode i s false c ip 0xdd n j keep)
    (d : DecoderState inst i s)
    (bad : ddUndefined b ∨ (b.extractLsb' 6 2 ≠ 3#2 ∧ b.extractLsb' 3 3 = 1#3)) :
    PathReplay i s := by
  rcases bad with bad | ⟨md,reg⟩
  · refine op.locked d k ?_
    intro z v
    change (Decode_Legacy_0 ip c).run _ = _
    rw [decodeLegacy0_run_of_opcodeDD _ _ _ _ op.legacy.1.1.2.1 (op.read z v) (d.mode.after v j)]
    exact congrArg some (dd_undefined _ _ ip c b bad (d.mode.after v k)
      (features d.hardware.machine.env _) (read z v))
  · refine (op.stopsTotal d.ready (msg := "unimplemented feature: unselected instruction form")
      (by decide +kernel) (ddStops (k := k) d.hardware.machine.env d.mode d.bytes ip c b) fun z v => ?_).path
    change (Decode_Legacy_0 ip c).run _ = _
    rw [decodeLegacy0_run_of_opcodeDD _ _ _ _ op.legacy.1.1.2.1 (op.read z v) (d.mode.after v j)]
    exact congrArg some (dd_unselected _ _ ip c b md reg (d.mode.after v k)
      (features d.hardware.machine.env _) (read z v))

end Kernel.Proofs.Direct.UserInstr.X87Odd
