import Kernel.Proofs.FxStateUserInstrDB

namespace Kernel.Proofs.Direct.UserInstr.Fx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

private def dbUnselected (b : BitVec 8) : Prop :=
  b.extractLsb' 3 3 = 1#3 ∨ b.extractLsb' 3 3 = 4#3 ∨ b.extractLsb' 3 3 = 6#3

private theorem db_mem_zero (c : Instruction_Context) (b : BitVec 8) (md : b.extractLsb' 6 2 ≠ 3#2)
    (bad : dbUnselected b) : Select_Legacy_0_Opcode_DB c true b = .ok 0 := by
  rcases bad with reg|reg|reg <;>
    simp [Select_Legacy_0_Opcode_DB,x86_runtime,pure,Except.pure,md,reg,HAnd.hAnd,AndOp.and,strictAnd]

variable [inst : Bindings]

private def dbTail (ip : Addr) (c : Instruction_Context) (b : BitVec 8) : Prefix.SM Unit := do
  Fault_Legacy_0_Opcode_DB_CPUID ip c b
  Unimplemented_Feature "unselected instruction form" false true

private theorem db_mem_error (s t : BusCpu) (ip : Addr) (c : Instruction_Context)
    (b : BitVec 8) (md : b.extractLsb' 6 2 ≠ 3#2) (bad : dbUnselected b)
    (mode : In64BitMode t) (feat : DecoderFeatures t)
    (read : (Mem_Fetch (BitVec.add ip 1#64) 8).run s = (.ok b,t)) :
    (Decode_Legacy_0_Opcode_DB ip c 0xdb).run s =
      if b.extractLsb' 3 3 = 1#3 then (dbTail ip c b).run t else (.error Prefix.ud,t) := by
  unfold Decode_Legacy_0_Opcode_DB
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _ (s := s) rfl).trans ?_
  refine (specM_bind_run _ _ read).trans ?_
  decoder_select t mode feat [] (db_mem_zero c b md bad)
  simp only [Int.reduceBEq,Bool.false_eq_true,↓reduceIte]
  rcases bad with reg|reg|reg
  · simp [x86_runtime,reg,HAnd.hAnd,AndOp.and,strictAnd]
    repeat refine (specM_bind_run _ _ mode).trans ?_
    rfl
  · cases lo2 : (b.extractLsb' 0 3 == 2#3) <;> cases lo3 : (b.extractLsb' 0 3 == 3#3) <;>
      simp [x86_runtime,md,reg,lo2,lo3,HAnd.hAnd,AndOp.and,strictAnd]
    all_goals repeat' first | rfl | refine (specM_bind_run _ _ mode).trans ?_
  · simp [x86_runtime,md,reg,HAnd.hAnd,AndOp.and,strictAnd]
    repeat' first | rfl | refine (specM_bind_run _ _ mode).trans ?_

variable {i : Fin 16} {s : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j k : Nat} {b : BitVec 8} {keep : Bool}

private theorem dbStops (env : Walk.PlatformControls inst) (mode : Prefix.Mode s)
    (mem : Prefix.Bytes i s) (ip : Addr) (c : Instruction_Context) (b : BitVec 8) :
    Prefix.Stops i s k "unimplemented feature: unselected instruction form" (dbTail ip c b) := by
  unfold dbTail Fault_Legacy_0_Opcode_DB_CPUID
  stops_ud "unimplemented feature: unselected instruction form"

theorem ModByte.dbReservedMemory (read : ModByte i s ip j k b)
    (op : Opcode i s false c ip 0xdb n j keep) (d : DecoderState inst i s)
    (md : b.extractLsb' 6 2 ≠ 3#2)
    (bad : b.extractLsb' 3 3 = 1#3 ∨ b.extractLsb' 3 3 = 4#3 ∨ b.extractLsb' 3 3 = 6#3) :
    PathReplay i s := by
  have run (z : BusCpu) (v : Prefix.Variant i s z) :
      (decoder false ip c).run (afterFetches z n) =
      some (if b.extractLsb' 3 3 = 1#3 then (dbTail ip c b).run (afterFetches z k)
        else (.error Prefix.ud,afterFetches z k)) := by
    change (Decode_Legacy_0 ip c).run _ = _
    rw [decodeLegacy0_run_of_opcodeDB _ _ _ _ op.legacy.1.1.2.1 (op.read z v) (d.mode.after v j)]
    exact congrArg some (db_mem_error _ _ ip c b md bad (d.mode.after v k)
      (features d.hardware.machine.env _) (read z v))
  by_cases gap : b.extractLsb' 3 3 = 1#3
  · simp only [ite_eq_left gap] at run
    exact (op.stopsTotal d.ready (msg := "unimplemented feature: unselected instruction form")
      (by decide +kernel) (dbStops d.hardware.machine.env d.mode d.bytes ip c b) run).path
  · simp only [ite_eq_right gap] at run
    exact op.locked d k run

end Kernel.Proofs.Direct.UserInstr.Fx
