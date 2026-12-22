import Kernel.Proofs.UserAccessMoveStop
import Kernel.Proofs.UserAccessMoveImm
import X86Proofs.Step.Decode.Legacy0OpcodeC6
import X86Proofs.Step.Decode.Legacy0OpcodeC7

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec UserAccess
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false
set_option pp.maxSteps 350

variable {s : BusCpu} {i : Fin 16} {ip : Addr} {c : Instruction_Context}
  {x b : BitVec 8} {n j : Nat} {keep esc : Bool}

private def group11Tail (b : BitVec 8) (last : Prefix.SM Unit) : Prefix.SM Unit := do
  if (b[5:3] == 0b001 and (← In_64Bit_Mode)) then
    liftM (Report_Invalid_Opcode)
  if (b[5:3] == 0b010 and (← In_64Bit_Mode)) then
    liftM (Report_Invalid_Opcode)
  if (b[5:3] == 0b011 and (← In_64Bit_Mode)) then
    liftM (Report_Invalid_Opcode)
  if (b[5:3] == 0b100 and (← In_64Bit_Mode)) then
    liftM (Report_Invalid_Opcode)
  if (b[5:3] == 0b101 and (← In_64Bit_Mode)) then
    liftM (Report_Invalid_Opcode)
  if (b[5:3] == 0b110 and (← In_64Bit_Mode)) then
    liftM (Report_Invalid_Opcode)
  if (b[7:6] == 0b11 and b[5:3] == 0b111 and b[2:0] == 0b001 and (← In_64Bit_Mode)) then
    liftM (Report_Invalid_Opcode)
  if (b[7:6] == 0b11 and b[5:3] == 0b111 and b[2:0] == 0b010 and (← In_64Bit_Mode)) then
    liftM (Report_Invalid_Opcode)
  if (b[7:6] == 0b11 and b[5:3] == 0b111 and b[2:0] == 0b011 and (← In_64Bit_Mode)) then
    liftM (Report_Invalid_Opcode)
  if (b[7:6] == 0b11 and b[5:3] == 0b111 and b[2:0] == 0b100 and (← In_64Bit_Mode)) then
    liftM (Report_Invalid_Opcode)
  if (b[7:6] == 0b11 and b[5:3] == 0b111 and b[2:0] == 0b101 and (← In_64Bit_Mode)) then
    liftM (Report_Invalid_Opcode)
  if (b[7:6] == 0b11 and b[5:3] == 0b111 and b[2:0] == 0b110 and (← In_64Bit_Mode)) then
    liftM (Report_Invalid_Opcode)
  if (b[7:6] == 0b11 and b[5:3] == 0b111 and b[2:0] == 0b111 and (← In_64Bit_Mode)) then
    liftM (Report_Invalid_Opcode)
  if (b[7:6] != 0b11 and b[5:3] == 0b111 and (← In_64Bit_Mode)) then
    liftM (Report_Invalid_Opcode)
  last

private def GroupStop (last act : Prefix.SM Unit) : Prop :=
  (∀ t, In64BitMode t → act.run t = (.error Prefix.ud,t)) ∨
  (∀ t, In64BitMode t → act.run t = last.run t)

private theorem GroupStop.mode {last : Prefix.SM Unit} (k : Bool → Prefix.SM Unit)
    (rest : GroupStop last (k true)) : GroupStop last (In_64Bit_Mode >>= k) := by
  rcases rest with bad|reach
  · exact .inl (fun t h => (specM_bind_run _ k h).trans (bad t h))
  · exact .inr (fun t h => (specM_bind_run _ k h).trans (reach t h))

private theorem GroupStop.guard {last : Prefix.SM Unit} (p : Bool) (k : Unit → Prefix.SM Unit)
    (rest : GroupStop last (k ())) :
    GroupStop last (if p then liftM Report_Invalid_Opcode >>= k else k ()) := by
  cases p
  · exact rest
  · exact .inl (fun _ _ => rfl)

private theorem group11Stop (b : BitVec 8) (last : Prefix.SM Unit) :
    GroupStop last (group11Tail b last) := by
  unfold group11Tail
  iterate 14
    refine GroupStop.mode _ ?_
    refine GroupStop.guard _ _ ?_
  exact .inr (fun _ _ => rfl)

variable [inst : Bindings]

private def GroupSelection (i : Fin 16) (s : BusCpu) (ip : Addr) (body : Prefix.SM Unit)
    (b : BitVec 8) : Prop :=
  ∃ a : Prefix.SM Unit, ((∀ k, MoveStep i s k a) ∨
    ∀ k, Prefix.Stops i s k "unimplemented feature: unselected instruction form" a) ∧
    ∀ z t : BusCpu, (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.ok b,t) →
      In64BitMode t → DecoderFeatures t → body.run z = a.run t

private theorem GroupSelection.stop {body last act : Prefix.SM Unit} (stop : GroupStop last act)
    (stops : ∀ k, Prefix.Stops i s k "unimplemented feature: unselected instruction form" last)
    (run : ∀ z t : BusCpu, (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.ok b,t) →
      In64BitMode t → DecoderFeatures t → body.run z = act.run t) :
    GroupSelection i s ip body b := by
  rcases stop with bad|reach
  · exact ⟨liftM Report_Invalid_Opcode,
      .inl (fun k => .inl (.inl ⟨_,k,.inr rfl,fun _ _ => rfl⟩)),
      fun z t rd m f => (run z t rd m f).trans (bad t m)⟩
  · exact ⟨last,.inr stops,fun z t rd m f => (run z t rd m f).trans (reach t m)⟩

private theorem Opcode.groupRM (op : Opcode i s esc c ip x n j keep) (d : DecoderState inst i s)
    (body : Prefix.SM Unit) (dispatch : op.RunsForm j body)
    (fail : ∀ (z t : BusCpu) (e : Prefix.Error),
      (Mem_Fetch (BitVec.add ip 1#64) 8).run z = (.error e,t) → body.run z = (.error e,t))
    (cases : ∀ b, GroupSelection i s ip body b) : PathReplay i s := by
  rcases op.modRM d body dispatch fail (fun b => (cases b).choose)
      (fun z t b => (cases b).choose_spec.2 z t) with done | ⟨b,k,form⟩
  · exact done
  · rcases (cases b).choose_spec.1 with step | stops
    · exact op.moveStep d (step k) form
    · exact (op.stopsTotal d.ready (by decide +kernel) (stops k) form).path

private def lastC6 (ip : Addr) (c : Instruction_Context) (b : BitVec 8) : Prefix.SM Unit := do
  Fault_Legacy_0_Opcode_C6_CPUID ip c b
  Unimplemented_Feature "unselected instruction form" false true

private def lastC7 (ip : Addr) (c : Instruction_Context) (b : BitVec 8) : Prefix.SM Unit := do
  Fault_Legacy_0_Opcode_C7_CPUID ip c b
  Unimplemented_Feature "unselected instruction form" false true

private theorem lastC6_stops (env : Walk.PlatformControls inst) (mode : Prefix.Mode s)
    (mem : Prefix.Bytes i s) (ip : Addr) (c : Instruction_Context) (b : BitVec 8) (k : Nat) :
    Prefix.Stops i s k "unimplemented feature: unselected instruction form" (lastC6 ip c b) := by
  unfold lastC6 Fault_Legacy_0_Opcode_C6_CPUID
  stops_ud "unimplemented feature: unselected instruction form"

private theorem lastC7_stops (env : Walk.PlatformControls inst) (mode : Prefix.Mode s)
    (mem : Prefix.Bytes i s) (ip : Addr) (c : Instruction_Context) (b : BitVec 8) (k : Nat) :
    Prefix.Stops i s k "unimplemented feature: unselected instruction form" (lastC7 ip c b) := by
  have size : (0 : Int) ≤ (if c.operand_size == 16 then 16 else 32) := by
    split <;> decide
  unfold lastC7 Fault_Legacy_0_Opcode_C7_CPUID
  stops_ud "unimplemented feature: unselected instruction form"

theorem Opcode.moveC6 (op : Opcode i s false c ip 0xC6 n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) : PathReplay i s := by
  refine op.groupRM d (Decode_Legacy_0_Opcode_C6 ip c) ?_ ?_ ?_
  · exact fun z v => decodeLegacy0_run_of_opcodeC6 _ _ _ _ op.legacy.1.1.2.1
      (op.read z v) (d.mode.after v j)
  · intro z t e read
    unfold Decode_Legacy_0_Opcode_C6
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  intro b
  by_cases hr : b.extractLsb' 3 3 = 0#3
  · by_cases hm : b.extractLsb' 6 2 = 3#2
    · refine ⟨_,.inl (fun k => MoveStep.regC6 (n := k) (c := c) d
        (op.low d) (b.extractLsb' 0 3)),?_⟩
      intro z t read mode f
      exact decodeLegacy0OpcodeC6_run_of_register z t ip c b hm hr mode f read
    · refine ⟨_,.inl (fun k => MoveStep.memC6 (n := k) d extra op.legacy
        (op.low d) _ (b.extractLsb' 0 3) hm),?_⟩
      intro z t read mode f
      exact decodeLegacy0OpcodeC6_run_of_memory z t ip c b hm hr mode f read
  · refine GroupSelection.stop (group11Stop b (lastC6 ip c b))
      (lastC6_stops d.hardware.machine.env d.mode d.bytes ip c b) ?_
    intro z t read mode _
    have sel : Select_Legacy_0_Opcode_C6 c true b = .ok 0 := by
      simp [Select_Legacy_0_Opcode_C6,x86_runtime,pure,Except.pure,hr,HAnd.hAnd,AndOp.and,strictAnd]
    unfold Decode_Legacy_0_Opcode_C6
    spec_bind_rfl
    spec_bind_with read
    spec_bind_with mode
    rw [sel]
    rfl

theorem Opcode.moveC7 (op : Opcode i s false c ip 0xC7 n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) : PathReplay i s := by
  refine op.groupRM d (Decode_Legacy_0_Opcode_C7 ip c) ?_ ?_ ?_
  · exact fun z v => decodeLegacy0_run_of_opcodeC7 _ _ _ _ op.legacy.1.1.2.1
      (op.read z v) (d.mode.after v j)
  · intro z t e read
    unfold Decode_Legacy_0_Opcode_C7
    spec_bind_rfl
    exact specM_bind_run_error _ _ read
  intro b
  by_cases hr : b.extractLsb' 3 3 = 0#3
  · by_cases hm : b.extractLsb' 6 2 = 3#2
    · refine ⟨_,.inl (fun k => MoveStep.regC7 (n := k) (c := c) d op.legacy
        (op.low d) (b.extractLsb' 0 3)),?_⟩
      intro z t read mode f
      exact decodeLegacy0OpcodeC7_run_of_register z t ip c b hm hr mode f read
    · refine ⟨_,.inl (fun k => MoveStep.memC7 (n := k) d extra op.legacy
        (op.low d) _ (b.extractLsb' 0 3) hm),?_⟩
      intro z t read mode f
      exact decodeLegacy0OpcodeC7_run_of_memory z t ip c b hm hr mode f read
  · refine GroupSelection.stop (group11Stop b (lastC7 ip c b))
      (lastC7_stops d.hardware.machine.env d.mode d.bytes ip c b) ?_
    intro z t read mode _
    have sel : Select_Legacy_0_Opcode_C7 c true b = .ok 0 := by
      simp [Select_Legacy_0_Opcode_C7,x86_runtime,pure,Except.pure,hr,HAnd.hAnd,AndOp.and,strictAnd]
    unfold Decode_Legacy_0_Opcode_C7
    spec_bind_rfl
    spec_bind_with read
    spec_bind_with mode
    rw [sel]
    rfl

end Kernel.Proofs.Direct.UserInstr
