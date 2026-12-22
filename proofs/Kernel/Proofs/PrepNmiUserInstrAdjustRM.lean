import Kernel.Proofs.PrepNmiUserInstrAdjustReg
import Kernel.Proofs.PrepNmiUserInstrAdjustMem

namespace Kernel.Proofs.Direct.UserInstr.Branch
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable [inst : Bindings] {i : Fin 16} {s z : BusCpu} {c : Instruction_Context} {ip : Addr}
  {n j k : Nat} {keep : Bool} {mr : BitVec 8}

theorem selectAdjustMemory (op : Opcode i s false c ip 0xff n j keep)
    (d : DecoderState inst i s) (byte : ModRM i s ip j k mr) (md : mr.extractLsb' 6 2 ≠ 3)
    (dec : Bool) (sel : mr.extractLsb' 3 3 = if dec then 1 else 0)
    (v : Prefix.Variant i s z) :
    (decoder false ip c).run (afterFetches z n) =
      some ((adjustMem c (BitVec.add ip 2#64) mr c.operand_size dec c.lock_prefix_present).run
        (afterFetches z k)) := by
  have mode := d.mode.after v k
  have feat := features d.hardware.machine.env (afterFetches z k)
  refine (decodeLegacy0_run_of_opcodeFF _ _ _ _ op.legacy.1.1.2.1 (op.read z v)
    (d.mode.after v j)).trans (congrArg some ?_)
  cases dec <;> cases lock : c.lock_prefix_present
  · exact decodeLegacy0OpcodeFF_run_of_inc_memory _ _ _ _ _ md sel lock mode feat (byte z v)
  · exact decodeLegacy0OpcodeFF_run_of_inc_memory_lock _ _ _ _ _ md sel lock mode feat (byte z v)
  · exact decodeLegacy0OpcodeFF_run_of_dec_memory _ _ _ _ _ md sel lock mode feat (byte z v)
  · exact decodeLegacy0OpcodeFF_run_of_dec_memory_lock _ _ _ _ _ md sel lock mode feat (byte z v)

theorem adjustRM (op : Opcode i s false c ip 0xff n j keep)
    (d : DecoderState inst i s) (extra : OperandState s) (byte : ModRM i s ip j k mr)
    (dec : Bool) (sel : mr.extractLsb' 3 3 = if dec then 1 else 0) : PathReplay i s := by
  by_cases md : mr.extractLsb' 6 2 = 3
  · exact adjustRegister op d byte md dec sel
  obtain ⟨w,width,size⟩ := generalWidth op.legacy
  refine adjustMemory (k := k) op d extra md dec (.inr width) ?_
  intro z v
  have eq := selectAdjustMemory op d byte md dec sel v
  rw [size] at eq
  exact eq

end Kernel.Proofs.Direct.UserInstr.Branch
