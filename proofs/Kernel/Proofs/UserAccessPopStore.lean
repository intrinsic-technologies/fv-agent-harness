import X86Proofs.Program.ReadWrite.PopMem
import Kernel.Proofs.UserAccessStackRun

namespace Kernel.Proofs.Direct.UserAccess
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false
set_option pp.maxSteps 370

variable {s : BusCpu} {i : Fin 16} {n : Nat} {asz : Int}

variable [inst : Bindings]

def popStore (width asz : Int) (seg : Segment) (addr : Addr) (base : Bool) :
    UserInstr.Prefix.SM Unit := do
  let (v,rsp) ← Instructions.Operations.POP width
  let delta : Addr := rsp - (← RSP)
  let dst : Addr ← do
    if base then
      Std.Bits.Zero_Extend (source_size := asz)
        (← (do Runtime.assert (asz ≤ 64); Runtime.assert (0 ≤ asz); pure (addr + delta)[0 +: asz])) 64
    else pure addr
  Logical_Mem_Write (size := width) seg dst v .Normal_Alignment false false .Memory_Type_Unknown false
  Write_RSP (size := 64) rsp

theorem StackReady.popStore (h : StackReady inst i s) (size : StackSize n)
    (sz : asz = 32 ∨ asz = 64) (seg : Segment) (addr : Addr) (base : Bool)
    (valid : ∀ dst, ∃ a, SegmentOK seg dst a) :
    StackRun i s (UserAccess.popStore n asz seg addr base) := by
  rcases popOp h.toAccessState h.stack h.code h.data size with ⟨e,err,bad⟩ | ⟨v,rd⟩
  · refine .failure e 464 err ?_
    intro z hz
    exact specM_bind_run_error _ _ (bad z hz)
  let dst := popMemAdjustedAddr asz.toNat base addr n
  let rsp := stackPtr s + BitVec.ofNat 64 (n/8)
  let rest : UserInstr.Prefix.SM Unit := do
    Logical_Mem_Write (size := n) seg dst v .Normal_Alignment false false .Memory_Type_Unknown false
    Write_RSP (size := 64) rsp
  have start (z : BusCpu) (hz : UserInstr.Prefix.Variant i s z) :
      (UserAccess.popStore n asz seg addr base).run z = rest.run (dataAccess z "load") := by
    unfold UserAccess.popStore
    spec_bind_with (rd z hz)
    spec_bind_with (rsp_run _)
    have ptr : stackPtr (dataAccess z "load") = stackPtr s := by
      obtain ⟨_,_,_,_,rfl⟩ := hz
      rfl
    rw [ptr]
    cases base
    · rfl
    · have lo : 0 ≤ asz := by omega
      have hi : asz ≤ 64 := by omega
      simp only [↓reduceIte,assert_of_true (decide_eq_true hi),assert_of_true (decide_eq_true lo),
        pure_bind,bitSliceGet_zero lo hi,stdZeroExtend_eq_pure (n := asz) (target := 64) _ (by omega)]
      have adj : stackPtr s + BitVec.ofNat 64 (n/8) - stackPtr s = BitVec.ofNat 64 (n/8) := by
        rw [BitVec.add_comm (stackPtr s),BitVec.add_sub_cancel]
      rw [adj]
      rfl
  obtain ⟨_,ok⟩ := valid dst
  have a := h.toAccessState.load
  rcases write a.hardware a.holes a.backed ok size.width v .Normal_Alignment false false
      .Memory_Type_Unknown false with ⟨e,err,fail⟩ | ⟨ops,hc,store⟩
  · refine ⟨.error e,s.GPR,(afterFetches (dataAccess s "load") 1).oracle,["load"],[],
      by simp [Confined],fun _ eq => by cases eq; exact err,?_⟩
    intro z hz
    rw [start z hz]
    refine (specM_bind_run_error _ _ (fail _ (variantLoad hz))).trans ?_
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl
  · let regs := ((Operand.reg 4 : Operand 64).write s rsp).GPR
    refine ⟨.ok (),regs,(afterStore (dataAccess s "load") ops).oracle,["store","load"],ops,
      hc,fun _ eq => by contradiction,?_⟩
    intro z hz
    rw [start z hz]
    unfold rest
    spec_bind_with (store _ (variantLoad hz))
    refine (writeRSP64_run _ rsp).trans ?_
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl

end Kernel.Proofs.Direct.UserAccess
