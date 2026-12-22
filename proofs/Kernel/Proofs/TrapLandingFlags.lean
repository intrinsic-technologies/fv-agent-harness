import Kernel.Proofs.TrapLandingCall

namespace Kernel.Proofs.Direct.SlotModel.TrapLanding
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

private theorem selected (old saved : Addr) (k : Nat)
    (hk : k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 14 ∨ k = 16 ∨ k = 17) :
    (RunNmi.iretFlags old saved).extractLsb' k 1 =
      (if k = 17 then old else saved).extractLsb' k 1 := by
  have hi : k < 64 := by omega
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  have zero : i = 0 := by omega
  subst i
  simp only [BitVec.getLsbD_extractLsb',Nat.add_zero,RunNmi.iretFlags,
    RFLAGS_Type.setCF,RFLAGS_Type.CF,RFLAGS_Type.setPF,RFLAGS_Type.PF,
    RFLAGS_Type.setAF,RFLAGS_Type.AF,RFLAGS_Type.setZF,RFLAGS_Type.ZF,
    RFLAGS_Type.setSF,RFLAGS_Type.SF,RFLAGS_Type.setTF,RFLAGS_Type.TF,
    RFLAGS_Type.setDF,RFLAGS_Type.DF,RFLAGS_Type.setOF,RFLAGS_Type.OF,
    RFLAGS_Type.setNT,RFLAGS_Type.NT,RFLAGS_Type.setRF,RFLAGS_Type.RF,
    RFLAGS_Type.setAC,RFLAGS_Type.AC,RFLAGS_Type.setID,RFLAGS_Type.ID,
    RFLAGS_Type.setIF,RFLAGS_Type.IF,RFLAGS_Type.setIOPL,RFLAGS_Type.IOPL,
    RFLAGS_Type.setVIF,RFLAGS_Type.VIF,RFLAGS_Type.setVIP,RFLAGS_Type.VIP,
    getLsbD_setSlice _ _ _ _ k hi]
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem zero_bit {f : Addr} {k : Nat} (h : f.extractLsb' k 1 = 0) :
    (BitVec.and f 0xfffffffffffffcff#64).extractLsb' k 1 = 0 := by
  change (f &&& 0xfffffffffffffcff#64).extractLsb' k 1 = 0
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have zero : i = 0 := by omega
  subst i
  have hz := congrArg (fun a : BitVec 1 => a.getLsbD 0) h
  simp only [BitVec.getLsbD_extractLsb',Nat.add_zero] at hz
  change f.getLsbD k = false at hz
  rw [BitVec.getLsbD_extractLsb',BitVec.getLsbD_and,Nat.add_zero,hz]
  rfl

theorem Clean.resume {f : Addr} (h : Clean f) (old : Addr) : Clean (resumeFlags old f) := by
  unfold resumeFlags
  constructor
  · rw [selected _ _ 8 (by decide)]
    exact zero_bit h.tf
  · rw [selected _ _ 9 (by decide)]
    exact zero_bit h.mask
  · rw [selected _ _ 10 (by decide)]
    exact zero_bit h.df
  · rw [selected _ _ 14 (by decide)]
    exact zero_bit h.nt
  · rw [selected _ _ 16 (by decide)]
    exact zero_bit h.rf

theorem resume_vm {old : Addr} (h : old.extractLsb' 17 1 = 0) (f : Addr) :
    (resumeFlags old f).extractLsb' 17 1 = 0 := by
  unfold resumeFlags
  rw [selected _ _ 17 (by decide)]
  exact h

end Kernel.Proofs.Direct.SlotModel.TrapLanding
