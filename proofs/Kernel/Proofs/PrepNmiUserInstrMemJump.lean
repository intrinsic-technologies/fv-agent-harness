import Kernel.Proofs.PrepNmiUserInstrAccess
import Kernel.Proofs.PrepNmiUserInstrIndirect

namespace Kernel.Proofs.Direct.UserInstr.Branch
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable [inst : Bindings] {i : Fin 16} {s z : BusCpu} {c : Instruction_Context}
  {ip : Addr} {n j k : Nat} {keep : Bool} {mr : BitVec 8}

def memTarget (c : Instruction_Context) (isCall : Bool) (dest : Addr) : MemBody :=
  fun _ _ endIP => do
    modify ({ · with Next_IP := endIP })
    Before.indirect c isCall dest

theorem selectMem (op : Opcode i s false c ip 0xff n j keep) (d : DecoderState inst i s)
    (byte : ModRM i s ip j k mr) (modNe : mr.extractLsb' 6 2 ≠ 3)
    (isCall : Bool) (sel : mr.extractLsb' 3 3 = if isCall then 2 else 4)
    (v : Prefix.Variant i s z) :
    (decoder false ip c).run (afterFetches z n) =
      some ((addressed c (BitVec.add ip 2#64) mr (readAt 64 (memTarget c isCall))).run
        (afterFetches z k)) := by
  have md := d.mode.after v k
  have feat := features d.hardware.machine.env (afterFetches z k)
  refine (decodeLegacy0_run_of_opcodeFF _ _ _ _ op.legacy.1.1.2.1 (op.read z v)
    (d.mode.after v j)).trans (congrArg some ?_)
  have width : indirectWidth c = 64 := by simp [indirectWidth,op.legacy.1.1.1]
  let p := BitVec.add ip 2#64
  suffices eq : (Decode_Legacy_0_Opcode_FF ip c).run (afterFetches z j) =
      (addressed c p mr (operandBody (indirectWidth c)
        (indirectSized c isCall (indirectWidth c)))).run (afterFetches z k) by
    rw [width] at eq
    exact eq
  cases isCall
  · exact decodeLegacy0OpcodeFF_run_of_jmp_memory _ _ _ _ _ modNe sel md feat (byte z v)
  · exact decodeLegacy0OpcodeFF_run_of_call_memory _ _ _ _ _ modNe sel md feat (byte z v)

theorem memoryTransfer (op : Opcode i s false c ip 0xff n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (byte : ModRM i s ip j k mr) (modNe : mr.extractLsb' 6 2 ≠ 3)
    (isCall : Bool) (sel : mr.extractLsb' 3 3 = if isCall then 2 else 4) :
    PathReplay i s := by
  refine readReplay (size := 64) (k := k) op d extra modNe (by unfold UserAccess.Width; decide)
    (memTarget c isCall) (fun _ v => selectMem op d byte modNe isCall sel v) ?_
  intro l dest seg ea endIP _ _
  intro run
  apply (Before.loaded s l endIP).replayIndirect op d extra isCall dest
  intro z v
  refine (run z v).trans (congrArg some ?_)
  rw [← Before.load_start v]
  exact nextStep (dataAccess (afterFetches z l) "load") endIP (Before.indirect c isCall dest)

theorem nearIndirect (op : Opcode i s false c ip 0xff n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (byte : ModRM i s ip j k mr)
    (isCall : Bool) (sel : mr.extractLsb' 3 3 = if isCall then 2 else 4) :
    PathReplay i s := by
  by_cases m : mr.extractLsb' 6 2 = 3
  · exact registerTransfer op d extra byte m isCall sel
  · exact memoryTransfer op d extra byte m isCall sel

end Kernel.Proofs.Direct.UserInstr.Branch
