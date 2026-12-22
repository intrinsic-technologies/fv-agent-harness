import Kernel.Proofs.FxStateUserInstrComiDecode
import Kernel.Proofs.FxStateUserInstrMove
import Kernel.Proofs.UserInstrImmByte

namespace Kernel.Proofs.Direct.UserInstr.Fx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

private def dbReserved (b : BitVec 8) : Prop :=
  b.extractLsb' 3 3 = 7 ∨ (b.extractLsb' 3 3 = 4 ∧
    (b.extractLsb' 0 3 = 5 ∨ b.extractLsb' 0 3 = 6 ∨ b.extractLsb' 0 3 = 7))

private theorem db_zero (c : Instruction_Context) (b : BitVec 8) (md : b.extractLsb' 6 2 = 3)
    (bad : dbReserved b) : Select_Legacy_0_Opcode_DB c true b = .ok 0 := by
  rcases bad with reg | ⟨reg,rm|rm|rm⟩
  · simp [Select_Legacy_0_Opcode_DB,x86_runtime,pure,Except.pure,md,reg,HAnd.hAnd,AndOp.and,strictAnd]
  all_goals
    simp [Select_Legacy_0_Opcode_DB,x86_runtime,pure,Except.pure,md,reg,rm,HAnd.hAnd,AndOp.and,strictAnd]

variable [inst : Bindings]

private theorem db_invalid (s t : BusCpu) (ip : Addr) (c : Instruction_Context)
    (b : BitVec 8) (md : b.extractLsb' 6 2 = 3) (bad : dbReserved b)
    (mode : In64BitMode t) (feat : DecoderFeatures t)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t)) :
    (Decode_Legacy_0_Opcode_DB ip c 0xdb).run s = (.error Prefix.ud,t) := by
  unfold Decode_Legacy_0_Opcode_DB
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _ (s := s) rfl).trans ?_
  refine (specM_bind_run _ _ read).trans ?_
  decoder_select t mode feat [] (db_zero c b md bad)
  simp only [Int.reduceBEq,Bool.false_eq_true,↓reduceIte]
  rcases bad with reg | ⟨reg,rm|rm|rm⟩
  · simp [x86_runtime,md,reg,HAnd.hAnd,AndOp.and,strictAnd]
    repeat' first | rfl | refine (specM_bind_run _ _ mode).trans ?_
  all_goals
    simp [x86_runtime,md,reg,rm,HAnd.hAnd,AndOp.and,strictAnd]
    repeat' first | rfl | refine (specM_bind_run _ _ mode).trans ?_

variable {i : Fin 16} {s : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j k : Nat} {b : BitVec 8} {keep : Bool}

theorem ModByte.dbRegister (read : ModByte i s ip j k b)
    (op : Opcode i s false c ip 0xdb n j keep) (d : DecoderState inst i s)
    (md : b.extractLsb' 6 2 = 3) : PathReplay i s := by
  have reg : ∀ r : BitVec 3, r ∈ [0,1,2,3] ∨ r = 4 ∨ (r = 5 ∨ r = 6) ∨ r = 7 := by decide
  have low : ∀ r : BitVec 3, r ∈ [0,1,2,3,4] ∨ (r = 5 ∨ r = 6 ∨ r = 7) := by decide
  have invalid (bad : dbReserved b) : PathReplay i s := by
    refine op.locked d k ?_
    intro z v
    change (Decode_Legacy_0 ip c).run _ = _
    rw [decodeLegacy0_run_of_opcodeDB _ _ _ _ op.legacy.1.1.2.1 (op.read z v) (d.mode.after v j)]
    exact congrArg some (db_invalid _ _ ip c b md bad (d.mode.after v k)
      (features d.hardware.machine.env _) (read z v))
  rcases reg (b.extractLsb' 3 3) with mov | ctrl | cmp | bad
  · exact read.move op d (.inr rfl) md mov
  · rcases low (b.extractLsb' 0 3) with sub | bad
    · exact read.control op d md ctrl sub
    · exact invalid (.inr ⟨ctrl,bad⟩)
  · exact read.comi op d (.inl rfl) md cmp
  · exact invalid (.inl bad)

end Kernel.Proofs.Direct.UserInstr.Fx
