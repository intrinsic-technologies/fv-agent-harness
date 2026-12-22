import Kernel.Proofs.UserInstrInterrupt
import Kernel.Proofs.UserInstrInvalid
import Kernel.Proofs.UserInstrImmWide
import Kernel.Proofs.PrepMsrUserInstr
import Kernel.Proofs.PrepNmiUserInstrRelative
import Kernel.Proofs.FxStateUserInstr9B

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {n j : Nat} {ip : Addr}
  {c : Instruction_Context} {keep : Bool} {x : BitVec 8}

def simplePrimary : List (BitVec 8) :=
  interruptPrimary ++ byteImmPrimary ++ wideImmPrimary ++ relativePrimary ++ [0xd6,0x9b]

def simpleEscape : List (BitVec 8) :=
  bswapOpcodes ++ systemEscape ++ branchEscape ++ [0x0b,0xb9,0xff]

theorem Opcode.morePrimary (op : Opcode i s false c ip x n j keep)
    (d : DecoderState inst i s) (member : x ∈ simplePrimary) : PathReplay i s := by
  simp only [simplePrimary,List.mem_append] at member
  rcases member with (((interrupt | byte) | wide) | relative) | rest
  · exact op.interrupts d interrupt
  · exact op.movByteImm d byte
  · exact op.movWideImm d wide
  · exact op.relativePrimary d relative
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at rest
    rcases rest with rfl | rfl
    · exact op.udSimple d rfl
    · exact op.fxWait d

theorem Opcode.moreEscape (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (member : x ∈ simpleEscape) : PathReplay i s := by
  simp only [simpleEscape,List.mem_append] at member
  rcases member with ((reverse | sys) | branch) | rest
  · exact op.bswap d reverse
  · exact op.system d sys
  · exact op.relativeEscape d branch
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at rest
    rcases rest with rfl | modrm
    · exact op.udSimple d rfl
    · exact op.udModRM d modrm

def basicMap (esc : Bool) : List (BitVec 8) :=
  (if esc then firstEscape else firstPrimary) ++ (if esc then simpleEscape else simplePrimary)

theorem DecoderState.basic (d : DecoderState inst i s) :
    PathReplay i s ∨ ∃ esc c ip x n j keep,
      Opcode i s esc c ip x n j keep ∧ x ∉ basicMap esc := by
  rcases d.reduce with done | ⟨esc,c,ip,x,n,j,keep,op,prior⟩
  · exact .inl done
  by_cases member : x ∈ (if esc then simpleEscape else simplePrimary)
  · left
    cases esc
    · exact op.morePrimary d member
    · exact op.moreEscape d member
  · exact .inr ⟨esc,c,ip,x,n,j,keep,op,fun h =>
      (List.mem_append.mp h).elim prior member⟩

end Kernel.Proofs.Direct.UserInstr
