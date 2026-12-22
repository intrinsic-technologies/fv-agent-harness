import Kernel.Proofs.PrepTablesUserInstrAddress

namespace Kernel.Proofs.Direct.UserInstr.TableCase
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {c : Instruction_Context}
  {ip next : Addr} {m : BitVec 8} {n j k : Nat} {keep : Bool} {g : TableOp}

theorem operandSize (h : TableCase i s g c ip m n j k keep) :
    c.operand_size = 16 ∨ c.operand_size = 32 ∨ c.operand_size = 64 := by
  rw [h.op.legacy.2.1,scanOperandSize]
  repeat' first | split | simp

theorem writeReg (h : TableCase i s g c ip m n j k keep) (d : DecoderState inst i s)
    (r : BitVec 5) (value : BitVec c.operand_size.toNat)
    (run : ∀ z, Prefix.Variant i s z →
      (decoder g.escape ip c).run (afterFetches z n) =
        some ((Write_GPR (size := c.operand_size) r value).run
          {afterFetches z k with Next_IP := BitVec.add ip 2#64})) :
    FullReplay i s := by
  let regs := Vector.set s.GPR (gprIndex r) (mergeGPR c.operand_size.toNat value s.GPR[gprIndex r])
  let u := {Regs.linear s (BitVec.add ip 2#64) s.RFLAGS with regs := regs}
  refine h.op.registers d.ready d.mode.lma u (.refl _) k (.straight rfl (h.next d)) ?_
  intro z v
  rw [run z v,writeGPR_run {afterFetches z k with Next_IP := BitVec.add ip 2#64}
    r c.operand_size (.inr h.operandSize) value
    ((d.mode.after v k).of_cs_lma_eq rfl rfl)]
  obtain ⟨_,_,_,_,rfl⟩ := v
  rfl

theorem store16 (h : TableCase i s g c ip m n j k keep) (d : DecoderState inst i s)
    {seg : Segment} {a pa : Addr} (hs : UserAccess.SegmentOK seg a pa)
    (l : Nat) (canon : Canonical next) (value : BitVec 16)
    (run : ∀ z, Prefix.Variant i s z →
      (decoder g.escape ip c).run (afterFetches z n) =
        some ((Logical_Mem_Write (size := 16) seg a value .Normal_Alignment false false
          .Memory_Type_Unknown false).run {afterFetches z l with Next_IP := next})) :
    FullReplay i s := by
  have src : UserAccess.AccessState inst i s := ⟨d.hardware,d.memory.holes,d.memory.slots i⟩
  have atL := (src.after l).next next
  let u := Regs.linear s next s.RFLAGS
  rcases UserAccess.write atL.hardware atL.holes atL.backed hs
    (n := 16) (.inr (.inl rfl)) value .Normal_Alignment false false .Memory_Type_Unknown false
      with ⟨e,err,bad⟩|⟨ops,confined,good⟩
  · let eff : MemEffect := ⟨(afterFetches (afterFetches s l) 1).oracle,[],[]⟩
    refine h.op.memoryFault d u (.refl _) eff (by intro x hx; cases hx) err ?_
    intro z v
    refine (run z v).trans ((congrArg some
      (bad _ (UserAccess.variantNext (UserAccess.variantAfter v l) next))).trans ?_)
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl
  · let eff : MemEffect := ⟨(dataAccess (afterFetches s l) "store").oracle,["store"],ops⟩
    refine h.op.memory d u (.refl _) eff confined (.straight rfl canon) ?_
    intro z v
    refine (run z v).trans ((congrArg some
      (good _ (UserAccess.variantNext (UserAccess.variantAfter v l) next))).trans ?_)
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl

end Kernel.Proofs.Direct.UserInstr.TableCase
