import Kernel.Proofs.UserInstrOperands
import X86Proofs.Step.Escape
import X86Proofs.Step.Decode.Legacy1OpcodeC8
import X86Proofs.Instructions.Bswap.Operation

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {i : Fin 16} {s z : BusCpu} {n j : Nat} {ip : Addr}
  {c : Instruction_Context} {keep esc : Bool} {x : BitVec 8}

theorem Prefix.Legacy.operand (h : Prefix.Legacy s c) :
    c.operand_size = 16 ∨ c.operand_size = 32 ∨ c.operand_size = 64 := by
  rw [h.2.1,scanOperandSize]
  cases c.rex_prefix_present <;> cases (c.rex_w == 0) <;> cases c.osz_prefix_present <;> simp

theorem Opcode.writeGpr [inst : Bindings] (op : Opcode i s esc c ip x n j keep)
    (d : DecoderState inst i s) (k : Nat) (a : Addr) (next : Canonical a)
    (r : BitVec 5) (N : Int) (width : N = 8 ∨ N = 16 ∨ N = 32 ∨ N = 64)
    (out : BitVec N.toNat)
    (run : ∀ z, Prefix.Variant i s z → (decoder esc ip c).run (afterFetches z n) =
      some ((Write_GPR (size := N) r out).run {afterFetches z k with Next_IP := a})) :
    FullReplay i s := by
  let u := {Regs.linear s a s.RFLAGS with
    regs := Vector.set s.GPR (gprIndex r) (mergeGPR N.toNat out s.GPR[gprIndex r])}
  refine op.registers d.ready d.mode.lma u (.refl _) k (.straight rfl next) ?_
  intro z v
  have m : In64BitMode {afterFetches z k with Next_IP := a} :=
    (d.mode.after v k).of_cs_lma_eq rfl rfl
  rw [run z v,writeGPR_run _ _ N width _ m]
  obtain ⟨_,_,_,_,rfl⟩ := v
  rfl

private theorem reverseValue (N : Int) (width : N = 16 ∨ N = 32 ∨ N = 64)
    (src : BitVec N.toNat) : ∃ out, Instructions.Operations.BSWAP N src = .ok out := by
  rcases width with rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨_,bswap_operation 32 (by decide) src⟩
  · exact ⟨_,bswap_operation 64 (by decide) src⟩

private theorem reverseRaw (mode : In64BitMode z) (eq : z.GPR = s.GPR)
    (c : Instruction_Context) (width : c.operand_size = 16 ∨ c.operand_size = 32 ∨
      c.operand_size = 64) (a : Addr) (x : BitVec 8)
    (r : BitVec 5) (reg : gprNumber c.rex_b4 c.rex_b3 (x.extractLsb' 0 3) = r)
    (out : BitVec c.operand_size.toNat)
    (reverse : Instructions.Operations.BSWAP c.operand_size
      (s.GPR[gprIndex r].setWidth c.operand_size.toNat) = .ok out) :
    (Instructions.BSWAP_GPRv a c x).run z =
      if c.lock_prefix_present then (.error Prefix.ud,z)
      else (Write_GPR (size := c.operand_size) r out).run {z with Next_IP := a} := by
  unfold Instructions.BSWAP_GPRv
  simp only [sliceInclusive_eq,bitSlice_get_bitVec,Int.reduceToNat,Int.reduceSub,Int.reduceAdd,
    concatBits_gprNumber,reg]
  spec_bind_with (readGPR_run _ _ _ (by omega) (by omega) mode)
  rw [← eq] at reverse
  cases c.lock_prefix_present
  · simp only [Bool.false_eq_true,↓reduceIte]
    spec_bind_rfl
    spec_bind_rfl
    rw [reverse]
    rfl
  · rfl

theorem Opcode.bswap [inst : Bindings] (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (member : x ∈ bswapOpcodes) : PathReplay i s := by
  let r := gprNumber c.rex_b4 c.rex_b3 (x.extractLsb' 0 3)
  let a := BitVec.add ip 1#64
  have width := op.legacy.operand
  obtain ⟨out,reverse⟩ := reverseValue c.operand_size width
    (s.GPR[gprIndex r].setWidth c.operand_size.toNat)
  have raw (z : BusCpu) (v : Prefix.Variant i s z) :
      (decoder true ip c).run (afterFetches z n) =
        some (if c.lock_prefix_present then (.error Prefix.ud,afterFetches z j)
          else (Write_GPR (size := c.operand_size) r out).run {afterFetches z j with Next_IP := a}) := by
    have m := d.mode.after v j
    change (Decode_Legacy_1 ip c).run _ = _
    rw [decodeLegacy1_run_of_bswapOpcode _ _ _ _ op.legacy.1.1.2.1 m x member (op.read z v),
      decodeLegacy1OpcodeC8_run_of_bswap _ _ _ _ m (features d.hardware.machine.env _)]
    exact congrArg some (reverseRaw m (v.gpr j) c width a x r rfl out reverse)
  cases lock : c.lock_prefix_present
  · refine (op.writeGpr d j a (Canonical.next (op.low d) (k := 1) (by decide))
      r c.operand_size (.inr width) out ?_).path
    intro z v
    rw [raw z v,lock]
    rfl
  · refine (op.ud d.ready ?_).path
    intro z v
    rw [raw z v,lock]
    rfl

end Kernel.Proofs.Direct.UserInstr
