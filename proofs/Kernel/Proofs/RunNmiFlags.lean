import Kernel.Proofs.RunNmiEntry
import Kernel.Proofs.PrepNmiFlags

namespace Kernel.Proofs.Direct.RunNmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000

def iretFlags (old saved : RFLAGS_Type) : RFLAGS_Type :=
  let old := RFLAGS_Type.setCF old (RFLAGS_Type.CF saved)
  let old := RFLAGS_Type.setPF old (RFLAGS_Type.PF saved)
  let old := RFLAGS_Type.setAF old (RFLAGS_Type.AF saved)
  let old := RFLAGS_Type.setZF old (RFLAGS_Type.ZF saved)
  let old := RFLAGS_Type.setSF old (RFLAGS_Type.SF saved)
  let old := RFLAGS_Type.setTF old (RFLAGS_Type.TF saved)
  let old := RFLAGS_Type.setDF old (RFLAGS_Type.DF saved)
  let old := RFLAGS_Type.setOF old (RFLAGS_Type.OF saved)
  let old := RFLAGS_Type.setNT old (RFLAGS_Type.NT saved)
  let old := RFLAGS_Type.setRF old (RFLAGS_Type.RF saved)
  let old := RFLAGS_Type.setAC old (RFLAGS_Type.AC saved)
  let old := RFLAGS_Type.setID old (RFLAGS_Type.ID saved)
  let old := RFLAGS_Type.setIF old (RFLAGS_Type.IF saved)
  let old := RFLAGS_Type.setIOPL old (RFLAGS_Type.IOPL saved)
  let old := RFLAGS_Type.setVIF old (RFLAGS_Type.VIF saved)
  let old := RFLAGS_Type.setVIP old (RFLAGS_Type.VIP saved)
  old

theorem saved_mask (b : X86.State Ram) :
    BitVec.and (expectedNmiSavedRflags b) (~~~RF_MASK) = BitVec.and b.RFLAGS (~~~RF_MASK) := by
  have h := PrepNmi.clean_saved b
  rw [PrepNmi.clean_mask,PrepNmi.clean_mask] at h
  exact h

private theorem copiedBit (old saved : Addr) (lo n k : Nat) (hk : k < 64) :
    (Runtime.setSlice old lo n (saved.extractLsb' lo n)).getLsbD k =
      if lo ≤ k ∧ k < lo + n then saved.getLsbD k else old.getLsbD k := by
  rw [getLsbD_setSlice _ _ _ _ _ hk]
  split
  · rename_i h
    rw [BitVec.getLsbD_extractLsb',decide_eq_true (show k-lo < n by omega),Bool.true_and,
      Nat.add_sub_cancel' h.1]
  · rfl

private theorem untouched (b : X86.State Ram) (vm : b.RFLAGS.extractLsb' 17 1 = 0)
    (k : Nat) (tf : k ≠ 8) (mask : k ≠ 9) (rf : k ≠ 16) (nt : k ≠ 14) :
    (clearFlags b.RFLAGS).getLsbD k = (expectedNmiSavedRflags b).getLsbD k := by
  have saved := congrArg (fun x : Addr => x.getLsbD k) (PrepNmi.clean_saved b)
  simp only [PrepNmi.clean,getLsbD_setSlice_one _ _ _ _ rf] at saved
  rw [saved]
  unfold clearFlags RFLAGS_Type.setNT RFLAGS_Type.setRF RFLAGS_Type.setVM
    RFLAGS_Type.setIF RFLAGS_Type.setTF
  rw [getLsbD_setSlice_one _ _ _ _ nt,getLsbD_setSlice_one _ _ _ _ rf]
  by_cases h : k = 17
  · subst k
    rw [getLsbD_setSlice_one_self _ _ _ (by decide)]
    have hz := congrArg (fun x : BitVec 1 => x.getLsbD 0) vm
    simp only [BitVec.getLsbD_extractLsb',Nat.add_zero] at hz
    exact hz.symm
  · rw [getLsbD_setSlice_one _ _ _ _ h,getLsbD_setSlice_one _ _ _ _ mask,
      getLsbD_setSlice_one _ _ _ _ tf]

private theorem uncovered {p : Prop} [Decidable p] {x y : Bool}
    (h : ¬p → y = x) : (if p then x else y) = x := by
  split
  · rfl
  · exact h (by assumption)

theorem restore_flags (b : X86.State Ram) (vm : b.RFLAGS.extractLsb' 17 1 = 0) :
    iretFlags (clearFlags b.RFLAGS) (expectedNmiSavedRflags b) = expectedNmiSavedRflags b := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [iretFlags,
    RFLAGS_Type.setCF,RFLAGS_Type.CF,RFLAGS_Type.setPF,RFLAGS_Type.PF,
    RFLAGS_Type.setAF,RFLAGS_Type.AF,RFLAGS_Type.setZF,RFLAGS_Type.ZF,
    RFLAGS_Type.setSF,RFLAGS_Type.SF,RFLAGS_Type.setTF,RFLAGS_Type.TF,
    RFLAGS_Type.setDF,RFLAGS_Type.DF,RFLAGS_Type.setOF,RFLAGS_Type.OF,
    RFLAGS_Type.setNT,RFLAGS_Type.NT,RFLAGS_Type.setRF,RFLAGS_Type.RF,
    RFLAGS_Type.setAC,RFLAGS_Type.AC,RFLAGS_Type.setID,RFLAGS_Type.ID,
    RFLAGS_Type.setIF,RFLAGS_Type.IF,RFLAGS_Type.setIOPL,RFLAGS_Type.IOPL,
    RFLAGS_Type.setVIF,RFLAGS_Type.VIF,RFLAGS_Type.setVIP,RFLAGS_Type.VIP,
    copiedBit _ _ _ _ k hk]
  iterate 16
    apply uncovered
    intro
  exact untouched b vm k (by omega) (by omega) (by omega) (by omega)

end Kernel.Proofs.Direct.RunNmi
