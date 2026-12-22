import Kernel.Proofs.PrepTablesUserInstrStack

namespace Kernel.Proofs.Direct.UserInstr.Selector
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open DescriptorRead

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {sel : Segment_Selector} {seg out : Segment}

theorem stack_index (ok : Allowed sel) (v : value sel = 0x00cff3000000ffff) :
    (Segment_Selector.Index sel).toNat = 4 := by
  have within := ok.2
  rw [offset] at within
  suffices h : ∀ k : Fin 8, PrepTables.gdtTable.word k.val = 0x00cff3000000ffff → k.val = 4 from
    h ⟨(Segment_Selector.Index sel).toNat,by omega⟩ v
  decide

theorem stack_selector (ok : Allowed sel) (v : value sel = 0x00cff3000000ffff)
    (rpl : Runtime.Unsigned (Segment_Selector.RPL sel) = 3) : sel = 0x23 := by
  have idx := stack_index ok v
  have ti : (Segment_Selector.TI sel).toNat = 0 := by
    have h := ok.1
    rw [isLocal,Except.ok.injEq,beq_eq_false_iff_ne] at h
    exact (show ∀ t : BitVec 1, t ≠ 1 → t.toNat = 0 from by decide) _ h
  have lt : sel.toNat < 65536 := sel.isLt
  apply BitVec.eq_of_toNat_eq
  change sel.toNat = 35
  change ((sel.extractLsb' 0 2).toNat : Int) = 3 at rpl
  change (sel.extractLsb' 3 13).toNat = 4 at idx
  change (sel.extractLsb' 2 1).toNat = 0 at ti
  simp only [BitVec.extractLsb',BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow,
    Nat.reducePow] at idx ti rpl
  omega

end Kernel.Proofs.Direct.UserInstr.Selector
