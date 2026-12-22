import Kernel.Proofs.UserAccessStackImm
import X86Proofs.Instructions.Push.Generated.Imm32.Decode
import X86Proofs.Instructions.Push.Generated.Imm8.Decode
import Kernel.Proofs.UserInstrMemory
import X86Proofs.Instructions.Push.Decode
import X86Proofs.Instructions.Pop.Decode
import X86Proofs.Instructions.Leave.Generated.Frame.Decode

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec UserAccess
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {c : Instruction_Context}
    {ip : Addr} {x : BitVec 8} {n j : Nat} {keep : Bool}

theorem DecoderState.stackReady (d : DecoderState inst i s) (extra : OperandState s) :
    StackReady inst i s :=
  ⟨⟨d.hardware,d.memory.holes,d.memory.slots i⟩,d.ready.fields.stack,
    by rw [extra.stackCode]; rfl,by rw [extra.flatStack]; rfl,extra.cs⟩

theorem Opcode.stackStep (op : Opcode i s false c ip x n j keep) (d : DecoderState inst i s)
    {act : Prefix.SM Unit} (step : StackStep i s j act)
    (decode : ∀ z, Prefix.Variant i s z → (Decode_Legacy_0 ip c).run (afterFetches z n) =
      some (act.run (afterFetches z j))) : FullReplay i s := by
  rcases step with ⟨e,k,bad,fail⟩ | ⟨r,next,regs,o,ev,ops,can,hc,f,run⟩
  · have fault : ∃ info : Exception_Info, e = .raised (.Exception_Info info) ∧
        (info.vector = GP_Exception ∨ info.vector = PF_Exception ∨ info.vector = UD_Exception) := by
      rcases bad with ⟨info,rfl,vec⟩|rfl
      · exact ⟨info,rfl,vec.imp_right Or.inl⟩
      · exact ⟨⟨UD_Exception,0,0⟩,rfl,.inr (.inr rfl)⟩
    obtain ⟨info,rfl,vec⟩ := fault
    exact .fault d.ready k info vec fun z v =>
      op.error v ((decode z v).trans (congrArg some (fail z v)))
  · let u : Regs := {Regs.linear s next s.RFLAGS with regs := regs}
    let eff : MemEffect := ⟨o,ev,ops⟩
    have replay (z : BusCpu) (v : Prefix.Variant i s z) :
        (decoder false ip c).run (afterFetches z n) = some (r,u.apply (eff.apply z)) := by
      refine (decode z v).trans (congrArg some ((run z v).trans ?_))
      obtain ⟨_,_,_,_,rfl⟩ := v
      rfl
    cases r with
    | error e => exact op.memoryFault d u (.refl _) eff hc (f e rfl) replay
    | ok y =>
      cases y
      exact op.memory d u (.refl _) eff hc (.straight rfl can) replay

def stackPushRegs : List (BitVec 8) := [0x50,0x51,0x52,0x53,0x54,0x55,0x56,0x57]
def stackPopRegs : List (BitVec 8) := [0x58,0x59,0x5a,0x5b,0x5c,0x5d,0x5e,0x5f]

theorem Opcode.stackRegisters (op : Opcode i s false c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (member : x ∈ stackPushRegs ∨ x ∈ stackPopRegs ∨ x = 0xc9) : FullReplay i s := by
  have h := (d.stackReady extra).after j
  have m := op.legacy.1.1.1
  have rex := op.legacy.1.1.2.1
  have can := Canonical.next (op.low d) (k := 1) (by decide)
  rcases member with push | pop | rfl
  · have byte : PushOpcode (UInt8.ofBitVec x) := by
      simp only [stackPushRegs,List.mem_cons,List.not_mem_nil,or_false] at push
      rcases push with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    refine op.stackStep d (.form can (pushRegForm h m _ x)) ?_
    intro z hz
    exact decodeLegacy0_run_of_pushOpcode _ _ _ _ rex (UInt8.ofBitVec x) byte (op.read z hz)
      (d.mode.after hz j) (features d.hardware.machine.env _)
  · have byte : PopOpcode (UInt8.ofBitVec x) := by
      simp only [stackPopRegs,List.mem_cons,List.not_mem_nil,or_false] at pop
      rcases pop with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    refine op.stackStep d (.form can (popRegForm h m _ x)) ?_
    intro z hz
    exact decodeLegacy0_run_of_popOpcode _ _ _ _ rex (UInt8.ofBitVec x) byte (op.read z hz)
      (d.mode.after hz j) (features d.hardware.machine.env _)
  · refine op.stackStep d (.form can (leaveForm h m _)) ?_
    intro z hz
    have mode := d.mode.after hz j
    rw [decodeLegacy0_run_of_opcodeC9 _ _ _ _ rex (op.read z hz) mode,
      decodeLegacy0OpcodeC9_run_of_leave _ _ _ mode (features d.hardware.machine.env _)]
    rfl

theorem Opcode.stackImmediate (op : Opcode i s false c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (member : x = 0x68 ∨ x = 0x6a) : FullReplay i s := by
  have h := d.stackReady extra
  have m := op.legacy.1.1.1
  have rex := op.legacy.1.1.2.1
  rcases member with rfl | rfl
  · refine op.stackStep d (pushWide h d m (op.low d)) ?_
    intro z hz
    have mode := d.mode.after hz j
    rw [decodeLegacy0_run_of_opcode68 _ _ _ _ rex (op.read z hz) mode,
      decodeLegacy0Opcode68_run_of_push _ _ _ mode (features d.hardware.machine.env _)]
    rfl
  · refine op.stackStep d (pushByte h d m (op.low d)) ?_
    intro z hz
    have mode := d.mode.after hz j
    rw [decodeLegacy0_run_of_opcode6A _ _ _ _ rex (op.read z hz) mode,
      decodeLegacy0Opcode6A_run_of_push _ _ _ mode (features d.hardware.machine.env _)]
    rfl

end Kernel.Proofs.Direct.UserInstr
