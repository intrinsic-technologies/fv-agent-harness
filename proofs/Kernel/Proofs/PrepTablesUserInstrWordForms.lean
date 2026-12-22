import Kernel.Proofs.PrepTablesUserInstrWord
import Kernel.Proofs.PrepTablesUserInstrToSeg
import X86Proofs.Step.Decode.Legacy1Opcode00
import X86Proofs.Step.Decode.Legacy1Opcode01

namespace Kernel.Proofs.Direct.UserInstr.TableCase.WordSource
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

def regForm (src : WordSource) (ip : Addr) (c : Instruction_Context) (m : BitVec 8) :
    Walk.Action Unit :=
  src.write c (BitVec.add ip 2#64) c.operand_size (Write_GPR (size := c.operand_size) (rmReg c m))

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {c : Instruction_Context}
  {ip : Addr} {m : BitVec 8} {n j k : Nat} {keep : Bool}

def memForm (src : WordSource) (c : Instruction_Context) (seg : Segment) (a next : Addr) :
    Walk.Action Unit :=
  src.write c next 16 (fun v =>
    Logical_Mem_Write (size := 16) seg a v .Normal_Alignment false false .Memory_Type_Unknown false)

theorem register (src : WordSource) (h : TableCase i s src.group c ip m n j k keep)
    (d : DecoderState inst i s) (hr : m.extractLsb' 3 3 = src.index)
    (hm : m.extractLsb' 6 2 = 3) : h.Route k (src.regForm ip c m) := by
  intro z v
  rw [h.dispatch d.mode v]
  apply congrArg some
  have mode := d.mode.after v k
  have hf := features d.hardware.machine.env (afterFetches z k)
  cases src
  · exact decodeLegacy1Opcode00_run_of_sldt_register _ _ ip c m hm hr mode hf (h.read z v)
  · exact decodeLegacy1Opcode00_run_of_str_register _ _ ip c m hm hr mode hf (h.read z v)
  · exact decodeLegacy1Opcode01_run_of_smsw_register _ _ ip c m hm hr mode hf (h.read z v)

theorem memory (src : WordSource) (h : TableCase i s src.group c ip m n j k keep)
    (d : DecoderState inst i s) (hr : m.extractLsb' 3 3 = src.index)
    (hm : m.extractLsb' 6 2 ≠ 3) : h.Route k (addrForm ip c m (src.memForm c)) := by
  intro z v
  rw [h.dispatch d.mode v]
  apply congrArg some
  have mode := d.mode.after v k
  have hf := features d.hardware.machine.env (afterFetches z k)
  cases src
  · exact decodeLegacy1Opcode00_run_of_sldt_memory _ _ ip c m hm hr mode hf (h.read z v)
  · exact decodeLegacy1Opcode00_run_of_str_memory _ _ ip c m hm hr mode hf (h.read z v)
  · exact decodeLegacy1Opcode01_run_of_smsw_memory _ _ ip c m hm hr mode hf (h.read z v)

theorem replay (src : WordSource) (h : TableCase i s src.group c ip m n j k keep)
    (d : DecoderState inst i s) (extra : OperandState s) (hr : m.extractLsb' 3 3 = src.index) :
    FullReplay i s := by
  by_cases hm : m.extractLsb' 6 2 = 3
  · have form := src.register h d hr hm
    cases lock : c.lock_prefix_present with
    | true =>
      refine h.invalid d k ?_
      intro z v
      rw [form z v,regForm,write,locked _ _ lock]
    | false =>
      refine h.writeReg d (rmReg c m) (src.value c.operand_size s) ?_
      intro z v
      rw [form z v,regForm,write_run _ d v k _ h.operandSize _ lock]
  · rcases h.address d extra hm _ (src.memory h d hr hm) with done|⟨seg,a,next,pa,l,canon,hs,form⟩
    · exact done
    cases lock : c.lock_prefix_present with
    | true =>
      refine h.invalid d l ?_
      intro z v
      rw [form z v,memForm,write,locked _ _ lock]
    | false =>
      refine h.store16 d hs l canon (src.value 16 s) ?_
      intro z v
      rw [form z v,memForm,write_run _ d v l next (w := 16) (.inl rfl) _ lock]

end Kernel.Proofs.Direct.UserInstr.TableCase.WordSource
