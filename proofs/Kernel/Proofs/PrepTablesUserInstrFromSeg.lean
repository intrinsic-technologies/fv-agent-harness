import Kernel.Proofs.PrepTablesUserInstrDest
import Kernel.Proofs.PrepTablesUserInstrToSeg
import X86Proofs.Step.Selector
import X86Proofs.Instructions.MovSreg.Operation

namespace Kernel.Proofs.Direct.UserInstr.TableCase
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {i : Fin 16} {s z : BusCpu} {c : Instruction_Context}
  {ip : Addr} {m : BitVec 8} {n j k : Nat} {keep : Bool} {r : BitVec 3}

theorem readSeg (valid : Is_Valid_Segment_Index r false = .ok true)
    (v : Prefix.Variant i s z) (l : Nat) :
    (Read_Segment r).run (afterFetches z l) = (.ok (segSelector s r),afterFetches z l) := by
  have hr : r.toNat < 6 := by
    have all : ∀ x : BitVec 3, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨
        x = 5 ∨ x = 6 ∨ x = 7 := by decide
    rcases all r with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | decide | cases valid
  rw [readSegment_run _ _ hr]
  obtain ⟨_,_,_,_,rfl⟩ := v
  simp only [segSelector,afterFetches,perturb,swap]

theorem movValue (s : BusCpu) {w : Int} (size : w = 16 ∨ w = 32 ∨ w = 64)
    (sel : BitVec 16) :
    (liftM (Instructions.Operations.MOV_from_SEG w sel) : Walk.Action (BitVec w.toNat)).run s =
      (.ok (movsregSpec w.toNat sel),s) := by
  rcases size with rfl|rfl|rfl
  · exact movsreg_operation s 16 (by decide) sel
  · exact movsreg_operation s 32 (by decide) sel
  · exact movsreg_operation s 64 (by decide) sel

def fromSegRegBody (c : Instruction_Context) (m : BitVec 8) (next : Addr) : Walk.Action Unit := do
  let src ← Read_Segment (m.extractLsb' 3 3)
  modify ({ · with Next_IP := next })
  let result ← Instructions.Operations.MOV_from_SEG c.operand_size src
  Write_GPR (size := c.operand_size) (rmReg c m) result

def fromSegMemBody [Bindings] (r : BitVec 3) (seg : Segment) (a next : Addr) : Walk.Action Unit := do
  let src ← Read_Segment r
  modify ({ · with Next_IP := next })
  let result ← Instructions.Operations.MOV_from_SEG 16 src
  Logical_Mem_Write (size := 16) seg a result .Normal_Alignment false false .Memory_Type_Unknown false

variable [inst : Bindings]

theorem fromSegReg (h : TableCase i s .fromSeg c ip m n j k keep) (d : DecoderState inst i s)
    (hm : m.extractLsb' 6 2 = 3) : FullReplay i s := by
  let r := m.extractLsb' 3 3
  let next := BitVec.add ip 2#64
  have form : h.Route k (guardSeg c r false (fromSegRegBody c m next)) := by
    intro z v
    rw [h.dispatch d.mode v]
    exact congrArg some (decodeLegacy0Opcode8C_run_of_register _ _ ip c m hm
      (d.mode.after v k) (features d.hardware.machine.env _) (h.read z v))
  rcases h.guarded d r false _ form with done|⟨valid,run⟩
  · exact done
  refine h.writeReg d (rmReg c m) (movsregSpec c.operand_size.toNat (segSelector s r)) ?_
  intro z v
  rw [run z v]
  apply congrArg some
  unfold fromSegRegBody
  spec_bind_with (readSeg valid v k)
  spec_bind_rfl
  spec_bind_with (movValue _ h.operandSize (segSelector s r))
  rfl

theorem fromSegMemForm (h : TableCase i s .fromSeg c ip m n j k keep)
    (d : DecoderState inst i s) (hm : m.extractLsb' 6 2 ≠ 3) :
    h.Route k (addrForm ip c m (fun seg a next =>
      guardSeg c (m.extractLsb' 3 3) false (fromSegMemBody (m.extractLsb' 3 3) seg a next))) := by
  intro z v
  rw [h.dispatch d.mode v]
  apply congrArg some
  simp only [TableOp.body]
  rw [decodeLegacy0Opcode8C_run_of_memory _ _ ip c m hm
    (d.mode.after v k) (features d.hardware.machine.env _) (h.read z v)]
  rfl

theorem fromSeg (h : TableCase i s .fromSeg c ip m n j k keep) (d : DecoderState inst i s)
    (extra : OperandState s) : FullReplay i s := by
  by_cases hm : m.extractLsb' 6 2 = 3
  · exact h.fromSegReg d hm
  let r := m.extractLsb' 3 3
  have form := h.fromSegMemForm d hm
  rcases h.address d extra hm _ form with done|⟨seg,a,next,pa,l,canon,hs,body⟩
  · exact done
  rcases h.guarded d r false _ body with done|⟨valid,run⟩
  · exact done
  refine h.store16 d hs l canon (movsregSpec 16 (segSelector s r)) ?_
  intro z v
  rw [run z v]
  apply congrArg some
  unfold fromSegMemBody
  spec_bind_with (readSeg valid v l)
  spec_bind_rfl
  spec_bind_with (movsreg_operation _ 16 (by decide) (segSelector s r))
  rfl

end Kernel.Proofs.Direct.UserInstr.TableCase
