import Kernel.Proofs.PrepNmiUserInstrIndirect
import Kernel.Proofs.PrepNmiUserInstrAdjust

namespace Kernel.Proofs.Direct.UserInstr.Branch
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable [inst : Bindings] {i : Fin 16} {s z : BusCpu} {c : Instruction_Context} {ip : Addr}
    {n j k : Nat} {mr : BitVec 8} {keep : Bool}

theorem selectAdjust (op : Opcode i s false c ip 0xff n j keep)
    (d : DecoderState inst i s) (byte : ModRM i s ip j k mr) (md : mr.extractLsb' 6 2 = 3)
    (dec : Bool) (sel : mr.extractLsb' 3 3 = if dec then 1 else 0) (v : Prefix.Variant i s z) :
    (decoder false ip c).run (afterFetches z n) =
      some ((adjustReg dec (BitVec.add ip 2#64) c (mr.extractLsb' 0 3)).run (afterFetches z k)) := by
  have mode := d.mode.after v k
  have feat := features d.hardware.machine.env (afterFetches z k)
  refine (decodeLegacy0_run_of_opcodeFF _ _ _ _ op.legacy.1.1.2.1 (op.read z v)
    (d.mode.after v j)).trans (congrArg some ?_)
  cases dec
  · exact decodeLegacy0OpcodeFF_run_of_inc_register _ _ _ _ _ md sel mode feat (byte z v)
  · exact decodeLegacy0OpcodeFF_run_of_dec_register _ _ _ _ _ md sel mode feat (byte z v)

theorem adjustRegister (op : Opcode i s false c ip 0xff n j keep)
    (d : DecoderState inst i s) (byte : ModRM i s ip j k mr) (md : mr.extractLsb' 6 2 = 3)
    (dec : Bool) (sel : mr.extractLsb' 3 3 = if dec then 1 else 0) : PathReplay i s := by
  obtain ⟨w,width,size⟩ := generalWidth op.legacy
  have run := fun z (v : Prefix.Variant i s z) => selectAdjust op d byte md dec sel v
  cases lock : c.lock_prefix_present with
  | true =>
    exact locked (k := k) op d fun z v => (run z v).trans
      (congrArg some (adjustReg_locked dec _ _ width size lock (d.mode.after v k)))
  | false =>
    let r := gprNumber c.rex_b4 c.rex_b3 (mr.extractLsb' 0 3)
    let out := adjust dec s.RFLAGS ((Operand.reg r : Operand w).read s)
    let endIP := BitVec.add ip 2#64
    apply FullReplay.path
    refine op.registers d.ready d.mode.lma (regOutputs s r out endIP)
      (SafeFlags.status _ out.2) k (.straight rfl (Canonical.next (op.low d) (k := 2) (by decide))) ?_
    intro z v
    refine (run z v).trans (congrArg some ?_)
    refine (adjustReg_run dec endIP _ width size lock (d.mode.after v k)).trans ?_
    exact congrArg (Prod.mk _) (adjustReg_outputs v dec k endIP r w)

end Kernel.Proofs.Direct.UserInstr.Branch
