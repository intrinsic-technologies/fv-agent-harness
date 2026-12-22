import Kernel.Proofs.PrepTablesUserInstrAddress
import Kernel.Proofs.PrepJoinSegment
import X86Proofs.Step.Decode.Legacy0Opcode8C

namespace Kernel.Proofs.Direct.UserInstr.TableCase
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

def guardSeg (c : Instruction_Context) (r : BitVec 3) (write : Bool)
    (body : Walk.Action Unit) : Walk.Action Unit := do
  if c.lock_prefix_present then
    liftM (Report_Invalid_Opcode)
  if (not (← Is_Valid_Segment_Index r write)) then
    liftM (Report_Invalid_Opcode)
  body

theorem segIndex (r : BitVec 3) (w : Bool) :
    Is_Valid_Segment_Index r w = .ok false ∨ Is_Valid_Segment_Index r w = .ok true := by
  have choose (b : Bool) :
      (Except.ok b : Except (Runtime.Error Empty) Bool) = .ok false ∨
      (Except.ok b : Except (Runtime.Error Empty) Bool) = .ok true := by
    cases b <;> simp
  unfold Is_Valid_Segment_Index
  exact choose _

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {c : Instruction_Context}
  {ip : Addr} {m : BitVec 8} {n j k l : Nat} {keep : Bool} {g : TableOp}

theorem guarded (h : TableCase i s g c ip m n j k keep) (d : DecoderState inst i s)
    (r : BitVec 3) (w : Bool) (a : Walk.Action Unit) (form : h.Route l (guardSeg c r w a)) :
    FullReplay i s ∨ (Is_Valid_Segment_Index r w = .ok true ∧ h.Route l a) := by
  cases lock : c.lock_prefix_present with
  | true =>
    refine .inl (h.invalid d l ?_)
    intro z v
    rw [form z v,guardSeg,lock]
    rfl
  | false =>
    rcases segIndex r w with bad|ok
    · refine .inl (h.invalid d l ?_)
      intro z v
      rw [form z v,guardSeg,lock]
      apply congrArg some
      spec_bind_with (liftM_run_of_ok bad (afterFetches z l))
      rfl
    · refine .inr ⟨ok,?_⟩
      intro z v
      rw [form z v,guardSeg,lock]
      apply congrArg some
      spec_bind_with (liftM_run_of_ok ok (afterFetches z l))
      rfl

def writeSeg (r : BitVec 3) (next : Addr) (src : Segment_Selector) : Walk.Action Unit := do
  modify ({ · with Next_IP := next })
  let result ← Instructions.Operations.MOV_to_SEG 16 src
  Write_Segment r result

theorem writeSeg_run (r : BitVec 3) (next : Addr) (src : Segment_Selector) (t : BusCpu) :
    (writeSeg r next src).run t = (Write_Segment r src).run {t with Next_IP := next} := by
  unfold writeSeg
  spec_bind_rfl
  spec_bind_with (liftM_run_of_ok (PrepJoin.Seg.source src) _)
  rfl

def rmReg (c : Instruction_Context) (m : BitVec 8) : BitVec 5 :=
  Runtime.concatBits (leftSize := 2) (rightSize := 3)
    (Runtime.concatBits (leftSize := 1) (rightSize := 1) c.rex_b4 c.rex_b3) (m.extractLsb' 0 3)

theorem toSegReg (h : TableCase i s .toSeg c ip m n j k keep) (d : DecoderState inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff)
    (hm : m.extractLsb' 6 2 = 3) : FullReplay i s := by
  let sel := s.GPR[gprIndex (rmReg c m)].setWidth 16
  let r := m.extractLsb' 3 3
  let next := BitVec.add ip 2#64
  have form : h.Route k (guardSeg c r true (writeSeg r next sel)) := by
    intro z v
    rw [h.dispatch d.mode v]
    apply congrArg some
    have md := d.mode.after v k
    have read : (Read_GPR (rmReg c m) 16).run (afterFetches z k) = (.ok sel,afterFetches z k) := by
      rw [readGPR16_run _ _ md,v.gpr]
    simp only [TableOp.body]
    rw [PrepJoin.Seg.select ip c m hm md (features d.hardware.machine.env _) (h.read z v)]
    unfold Instructions.MOV_SEG_GPR16
    exact specM_bind_run _ _ read
  rcases h.guarded d r true _ form with done|⟨valid,run⟩
  · exact done
  refine h.op.assignSegment d gap valid sel k false (h.next d) ?_
  intro z v
  rw [run z v,writeSeg_run]
  rfl

def toSegMemBody (c : Instruction_Context) (r : BitVec 3)
    (seg : Segment) (a next : Addr) : Walk.Action Unit :=
  guardSeg c r true
    (Logical_Mem_Read seg a 16 .Memory_Read .Normal_Alignment false >>= writeSeg r next)

theorem toSegMemForm (h : TableCase i s .toSeg c ip m n j k keep)
    (d : DecoderState inst i s) (hm : m.extractLsb' 6 2 ≠ 3) :
    h.Route k (addrForm ip c m (toSegMemBody c (m.extractLsb' 3 3))) := by
  have pick : Select_Legacy_0_Opcode_8E c true m = .ok 2 :=
    selectLegacy0Opcode8C_run_of_memory c m hm
  intro z v
  rw [h.dispatch d.mode v]
  apply congrArg some
  simp only [TableOp.body]
  change (Decode_Legacy_0_Opcode_8E ip c).run (afterFetches z j) =
    (Instructions.MOV_SEG_MEMw (BitVec.add ip 2#64) c (m.extractLsb' 6 2)
      (m.extractLsb' 3 3) (m.extractLsb' 0 3)).run (afterFetches z k)
  unfold Decode_Legacy_0_Opcode_8E
  decode_modrm_form (afterFetches z j) (afterFetches z k) ip (h.read z v) (d.mode.after v k)
    (features d.hardware.machine.env (afterFetches z k)) pick

theorem toSeg (h : TableCase i s .toSeg c ip m n j k keep) (d : DecoderState inst i s)
    (extra : OperandState s) (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff) :
    FullReplay i s := by
  by_cases hm : m.extractLsb' 6 2 = 3
  · exact h.toSegReg d gap hm
  rcases h.address d extra hm _ (h.toSegMemForm d hm) with done|⟨seg,a,next,pa,l,canon,hs,form⟩
  · exact done
  let r := m.extractLsb' 3 3
  rcases h.guarded d r true _ form with done|⟨valid,checked⟩
  · exact done
  rcases h.read16 d hs (writeSeg r next) checked with done|⟨sel,run⟩
  · exact done
  refine h.op.assignSegment d gap valid sel l true canon ?_
  intro z v
  rw [run z v,writeSeg_run]
  rfl

end Kernel.Proofs.Direct.UserInstr.TableCase
