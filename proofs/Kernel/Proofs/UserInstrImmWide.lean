import Kernel.Proofs.UserInstrBswap
import Kernel.Proofs.UserInstrImmByte
import X86Proofs.Instructions.Mov.Form

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable [inst : Bindings] {i : Fin 16} {s z t : BusCpu} {n j size : Nat} {ip : Addr}
  {c : Instruction_Context} {keep : Bool} {x : BitVec 8}

def wideImmPrimary : List (BitVec 8) := [0xb8,0xb9,0xba,0xbb,0xbc,0xbd,0xbe,0xbf]

private theorem decodeWideImm (op : Opcode i s false c ip x n j keep) (d : DecoderState inst i s)
    (member : x ∈ wideImmPrimary) (v : Prefix.Variant i s z) :
    (decoder false ip c).run (afterFetches z n) =
      some ((Instructions.MOV_GPRv_IMMv (BitVec.add ip 1#64) c x).run (afterFetches z j)) := by
  have h : UInt8.ofBitVec x ∈ [0xb8,0xb9,0xba,0xbb,0xbc,0xbd,0xbe,0xbf] := by
    simp only [wideImmPrimary,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have m := d.mode.after v j
  have f := features d.hardware.machine.env (afterFetches z j)
  change (Decode_Legacy_0 ip c).run _ = _
  rw [decodeLegacy0_run_of_opcodeB8toBF _ _ _ _ op.legacy.1.1.2.1 _ h (op.read z v) m]
  apply congrArg some
  unfold Decode_Legacy_0_Opcode_B8
  decoder_select _ m f [] (by intros; rfl)
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _ (s := afterFetches z j) rfl).trans ?_
  exact specM_bind_pure_unit_run _ _

private theorem wideImmError (x : BitVec 8) (w : c.operand_size = size)
    {e : Prefix.Error} (read : (Mem_Fetch ip size).run s = (.error e,t)) :
    (Instructions.MOV_GPRv_IMMv ip c x).run s = (.error e,t) := by
  have fixed : {c with operand_size := (size : Int)} = c := by rw [← w]
  rw [← fixed]
  unfold Instructions.MOV_GPRv_IMMv
  exact specM_bind_run_error _ _ read

private theorem wideImmLocked (x : BitVec 8) (width : size = 16 ∨ size = 32 ∨ size = 64)
    (w : c.operand_size = size) (lock : c.lock_prefix_present = true)
    (imm : BitVec size) (read : (Mem_Fetch ip size).run s = (.ok imm,t)) :
    (Instructions.MOV_GPRv_IMMv ip c x).run s = (.error Prefix.ud,t) := by
  have fixed : {c with operand_size := (size : Int), lock_prefix_present := true} = c := by
    rw [← w,← lock]
  rw [← fixed]
  unfold Instructions.MOV_GPRv_IMMv
  spec_bind_with read
  rcases width with rfl | rfl | rfl <;> rfl

private theorem wideImmOK (x : BitVec 8) (width : size = 16 ∨ size = 32 ∨ size = 64)
    (w : c.operand_size = size) (lock : c.lock_prefix_present = false)
    (imm : BitVec size) (read : (Mem_Fetch ip size).run s = (.ok imm,t))
    (m : In64BitMode t) :
    (Instructions.MOV_GPRv_IMMv ip c x).run s =
      (.ok (),writeResult t (.reg (gprNumber c.rex_b4 c.rex_b3 (x.extractLsb' 0 3)))
        (movSpec imm) (BitVec.add ip (BitVec.ofNat 64 (size / 8)))) := by
  rcases width with rfl | other
  · exact mov_r16_imm16_form s t ip c x w lock imm read m
  · exact mov_r_imm_form s t ip c x size other.symm w lock imm read m

theorem Opcode.movWideImm (op : Opcode i s false c ip x n j keep) (d : DecoderState inst i s)
    (member : x ∈ wideImmPrimary) : PathReplay i s := by
  obtain ⟨len,width,w⟩ : ∃ len : Nat, (len = 16 ∨ len = 32 ∨ len = 64) ∧ c.operand_size = len := by
    rcases op.legacy.operand with h | h | h
    · exact ⟨16,by decide,h⟩
    · exact ⟨32,by decide,h⟩
    · exact ⟨64,by decide,h⟩
  let a := BitVec.add ip 1#64
  obtain ⟨r,k,f,read⟩ := d.fetch (n := j) a len (.inr width)
  cases r with
  | error e =>
    refine op.fetchError d k (f e rfl) ?_
    intro z v
    rw [decodeWideImm op d member v]
    exact congrArg some (wideImmError x w (read z v))
  | ok imm =>
    cases lock : c.lock_prefix_present
    · have next : Canonical (BitVec.add a (BitVec.ofNat 64 (len / 8))) := by
        change Canonical (ip + 1#64 + BitVec.ofNat 64 (len / 8))
        rw [BitVec.add_assoc]
        rcases width with rfl | rfl | rfl
        · exact Canonical.next (op.low d) (k := 3) (by decide)
        · exact Canonical.next (op.low d) (k := 5) (by decide)
        · exact Canonical.next (op.low d) (k := 9) (by decide)
      let dest := gprNumber c.rex_b4 c.rex_b3 (x.extractLsb' 0 3)
      refine op.wrote d k _ next (.reg dest) ⟨_,.inl rfl⟩ (movSpec imm) ?_
      intro z v
      rw [decodeWideImm op d member v]
      exact congrArg some (wideImmOK x width w lock imm (read z v) (d.mode.after v k))
    · refine op.locked d k ?_
      intro z v
      rw [decodeWideImm op d member v]
      exact congrArg some (wideImmLocked x width w lock imm (read z v))

end Kernel.Proofs.Direct.UserInstr
