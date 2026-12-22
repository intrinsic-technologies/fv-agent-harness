import Kernel.Proofs.WriteAlu32Spec
import X86Proofs.Step.PrefixScan

set_option autoImplicit false

namespace Kernel.Proofs.Direct.UserStepBus.WriteAlu
open X86 X86.Helpers X86.Machine X86Proofs

theorem prefix32 (ds : Segment) (segs : PrefixSegments) (rex : Option UInt8)
    (hrex : RexNoWPrefix (rex.getD 0x40).toBitVec) (am : AddrMode)
    (hx : rexX (rex.getD 0x40).toBitVec = am.rexX)
    (hb : rexB (rex.getD 0x40).toBitVec = am.rexB) :
    let ctx := scanContext ds segs rex.toList
    (∀ b ∈ rex.toList, ScanPrefix b) ∧ rex.toList.length ≤ 1 ∧
    ctx.operand_size = 32 ∧ ctx.address_size = 64 ∧ ctx.rex2_prefix_present = false ∧
    ctx.lock_prefix_present = false ∧ ctx.rex_r4 = 0 ∧
    ctx.rex_r3 = rexR (rex.getD 0x40).toBitVec ∧ AddrContext ctx am := by
  cases rex with
  | none => exact ⟨by simp,by decide,rfl,rfl,rfl,rfl,rfl,rfl,AddrContext.legacy _ am hx.symm hb.symm⟩
  | some b =>
    change RexNoWPrefix b.toBitVec at hrex
    dsimp only [Option.toList,Option.getD]
    rw [scanContext_rex _ _ hrex.rexPrefix]
    exact ⟨by simpa using hrex.rexPrefix.scanPrefix,by simp,hrex.operand_size ds,
      rfl,rfl,rfl,rfl,rfl,AddrContext.rex _ _ am hx hb⟩

end Kernel.Proofs.Direct.UserStepBus.WriteAlu
