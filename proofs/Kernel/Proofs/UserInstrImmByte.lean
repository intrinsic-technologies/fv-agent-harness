import Kernel.Proofs.UserInstrOperands
import X86Proofs.Step.Decode.Legacy0
import X86Proofs.Instructions.Mov.Generated.R8Imm8.Form

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable [inst : Bindings] {i : Fin 16} {s z : BusCpu} {n j : Nat} {ip : Addr}
  {c : Instruction_Context} {keep esc : Bool} {x : BitVec 8}

theorem Opcode.fetchError (op : Opcode i s esc c ip x n j keep) (d : DecoderState inst i s)
    (k : Nat) {e : Prefix.Error} (fault : Prefix.Fault e)
    (run : ∀ z, Prefix.Variant i s z →
      (decoder esc ip c).run (afterFetches z n) = some (.error e,afterFetches z k)) :
    PathReplay i s := by
  obtain ⟨info,rfl,hw⟩ := fault
  exact (FullReplay.fault d.ready k info (hw.imp_right Or.inl) fun z v =>
    op.error v (run z v)).path

theorem Opcode.locked (op : Opcode i s esc c ip x n j keep) (d : DecoderState inst i s)
    (k : Nat) (run : ∀ z, Prefix.Variant i s z →
      (decoder esc ip c).run (afterFetches z n) = some (.error Prefix.ud,afterFetches z k)) :
    PathReplay i s :=
  (FullReplay.fault d.ready k ⟨UD_Exception,0,0⟩ (.inr (.inr rfl)) fun z v =>
    op.error v (run z v)).path

theorem Opcode.wrote (op : Opcode i s esc c ip x n j keep) (d : DecoderState inst i s)
    (k : Nat) (a : Addr) (next : Canonical a)
    {N : Nat} (dst : Operand N) (which : ∃ r, dst = .reg r ∨ dst = .regHigh r)
    (out : BitVec N)
    (run : ∀ z, Prefix.Variant i s z → (decoder esc ip c).run (afterFetches z n) =
      some (.ok (),writeResult (afterFetches z k) dst out a)) : PathReplay i s := by
  let u := {Regs.linear s a s.RFLAGS with regs := (writeResult s dst out a).GPR}
  refine (op.registers d.ready d.mode.lma u (.refl _) k (.straight rfl next) ?_).path
  intro z v
  rw [run z v]
  obtain ⟨_,_,_,_,rfl⟩ := v
  obtain ⟨r,rfl | rfl⟩ := which <;> rfl

def byteImmPrimary : List (BitVec 8) := [0xb0,0xb1,0xb2,0xb3,0xb4,0xb5,0xb6,0xb7]

private theorem decodeByteImm (op : Opcode i s false c ip x n j keep) (d : DecoderState inst i s)
    (member : x ∈ byteImmPrimary) (v : Prefix.Variant i s z) :
    (decoder false ip c).run (afterFetches z n) =
      some ((Instructions.MOV_GPR8_IMMb_B0 (BitVec.add ip 1#64) c x).run (afterFetches z j)) := by
  have h : UInt8.ofBitVec x ∈ [0xb0,0xb1,0xb2,0xb3,0xb4,0xb5,0xb6,0xb7] := by
    simp only [byteImmPrimary,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have m := d.mode.after v j
  have f := features d.hardware.machine.env (afterFetches z j)
  change (Decode_Legacy_0 ip c).run _ = _
  rw [decodeLegacy0_run_of_opcodeB0toB7 _ _ _ _ op.legacy.1.1.2.1 _ h (op.read z v) m]
  apply congrArg some
  unfold Decode_Legacy_0_Opcode_B0
  decoder_select _ m f [] (by intros; rfl)
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _ (s := afterFetches z j) rfl).trans ?_
  exact specM_bind_pure_unit_run _ _

theorem Opcode.movByteImm (op : Opcode i s false c ip x n j keep) (d : DecoderState inst i s)
    (member : x ∈ byteImmPrimary) : PathReplay i s := by
  let a := BitVec.add ip 1#64
  obtain ⟨r,k,f,read⟩ := d.bytes.fetch (n := j) a
  cases r with
  | error e =>
    refine op.fetchError d k (f e rfl) ?_
    intro z v
    rw [decodeByteImm op d member v]
    unfold Instructions.MOV_GPR8_IMMb_B0
    exact congrArg some (specM_bind_run_error _ _ (read z v))
  | ok imm =>
    cases lock : c.lock_prefix_present
    · let dst := Operand.gpr8 (gprNumber c.rex_b4 c.rex_b3 (x.extractLsb' 0 3)) (byteRex c)
      have next : Canonical (BitVec.add a 1#64) := by
        change Canonical (ip + 1#64 + 1#64)
        rw [BitVec.add_assoc]
        exact Canonical.next (op.low d) (k := 2) (by decide)
      refine op.wrote d k _ next dst ?_ (movSpec imm) ?_
      · unfold dst Operand.gpr8
        split
        · exact ⟨_,.inr rfl⟩
        · exact ⟨_,.inl rfl⟩
      intro z v
      rw [decodeByteImm op d member v]
      exact congrArg some (mov_r8_imm8_gpr8_form _ _ a c x lock imm (read z v) (d.mode.after v k))
    · refine op.locked d k ?_
      intro z v
      rw [decodeByteImm op d member v]
      unfold Instructions.MOV_GPR8_IMMb_B0
      rw [specM_bind_run _ _ (read z v),lock]
      rfl

end Kernel.Proofs.Direct.UserInstr
