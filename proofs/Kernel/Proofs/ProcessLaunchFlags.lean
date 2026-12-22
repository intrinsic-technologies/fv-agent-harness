import Kernel.Proofs.ScheduleRunIretPost

namespace Kernel.Proofs.Direct.ProcessLaunch
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

private theorem copied (old saved : Addr) (lo n j : Nat) (hj : j < 64) :
    (Runtime.setSlice old lo n (saved.extractLsb' lo n)).getLsbD j =
      if lo ≤ j ∧ j < lo + n then saved.getLsbD j else old.getLsbD j := by
  rw [getLsbD_setSlice _ _ _ _ _ hj]
  split
  · rename_i h
    rw [BitVec.getLsbD_extractLsb',decide_eq_true (show j-lo < n by omega),Bool.true_and,
      Nat.add_sub_cancel' h.1]
  · rfl

theorem iret_clean (old : Addr) (vm : old.extractLsb' 17 1 = 0) :
    RunNmi.iretFlags old (SysTransition.sanitize 2) &&& 0x3f7fd5 = 0 := by
  have v17 : old.getLsbD 17 = false := by
    have h := congrArg (fun z : BitVec 1 => z.getLsbD 0) vm
    simpa [BitVec.getLsbD_extractLsb'] using h
  have e17 : old[17] = false := by simpa [BitVec.getLsbD_eq_getElem] using v17
  have s2 : SysTransition.sanitize 2 = 2#64 := by decide
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_and,s2]
  simp only [RunNmi.iretFlags,
    RFLAGS_Type.setCF,RFLAGS_Type.CF,RFLAGS_Type.setPF,RFLAGS_Type.PF,
    RFLAGS_Type.setAF,RFLAGS_Type.AF,RFLAGS_Type.setZF,RFLAGS_Type.ZF,
    RFLAGS_Type.setSF,RFLAGS_Type.SF,RFLAGS_Type.setTF,RFLAGS_Type.TF,
    RFLAGS_Type.setDF,RFLAGS_Type.DF,RFLAGS_Type.setOF,RFLAGS_Type.OF,
    RFLAGS_Type.setNT,RFLAGS_Type.NT,RFLAGS_Type.setRF,RFLAGS_Type.RF,
    RFLAGS_Type.setAC,RFLAGS_Type.AC,RFLAGS_Type.setID,RFLAGS_Type.ID,
    RFLAGS_Type.setIF,RFLAGS_Type.IF,RFLAGS_Type.setIOPL,RFLAGS_Type.IOPL,
    RFLAGS_Type.setVIF,RFLAGS_Type.VIF,RFLAGS_Type.setVIP,RFLAGS_Type.VIP,
    copied _ _ _ _ j hj]
  match j, hj with
  | 0, _ => simp (config := {decide := true}) [v17,e17]
  | 1, _ => simp (config := {decide := true}) [v17,e17]
  | 2, _ => simp (config := {decide := true}) [v17,e17]
  | 3, _ => simp (config := {decide := true}) [v17,e17]
  | 4, _ => simp (config := {decide := true}) [v17,e17]
  | 5, _ => simp (config := {decide := true}) [v17,e17]
  | 6, _ => simp (config := {decide := true}) [v17,e17]
  | 7, _ => simp (config := {decide := true}) [v17,e17]
  | 8, _ => simp (config := {decide := true}) [v17,e17]
  | 9, _ => simp (config := {decide := true}) [v17,e17]
  | 10, _ => simp (config := {decide := true}) [v17,e17]
  | 11, _ => simp (config := {decide := true}) [v17,e17]
  | 12, _ => simp (config := {decide := true}) [v17,e17]
  | 13, _ => simp (config := {decide := true}) [v17,e17]
  | 14, _ => simp (config := {decide := true}) [v17,e17]
  | 15, _ => simp (config := {decide := true}) [v17,e17]
  | 16, _ => simp (config := {decide := true}) [v17,e17]
  | 17, _ => simp (config := {decide := true}) [v17,e17]
  | 18, _ => simp (config := {decide := true}) [v17,e17]
  | 19, _ => simp (config := {decide := true}) [v17,e17]
  | 20, _ => simp (config := {decide := true}) [v17,e17]
  | 21, _ => simp (config := {decide := true}) [v17,e17]
  | 22, _ => simp (config := {decide := true}) [v17,e17]
  | 23, _ => simp (config := {decide := true}) [v17,e17]
  | 24, _ => simp (config := {decide := true}) [v17,e17]
  | 25, _ => simp (config := {decide := true}) [v17,e17]
  | 26, _ => simp (config := {decide := true}) [v17,e17]
  | 27, _ => simp (config := {decide := true}) [v17,e17]
  | 28, _ => simp (config := {decide := true}) [v17,e17]
  | 29, _ => simp (config := {decide := true}) [v17,e17]
  | 30, _ => simp (config := {decide := true}) [v17,e17]
  | 31, _ => simp (config := {decide := true}) [v17,e17]
  | 32, _ => simp (config := {decide := true}) [v17,e17]
  | 33, _ => simp (config := {decide := true}) [v17,e17]
  | 34, _ => simp (config := {decide := true}) [v17,e17]
  | 35, _ => simp (config := {decide := true}) [v17,e17]
  | 36, _ => simp (config := {decide := true}) [v17,e17]
  | 37, _ => simp (config := {decide := true}) [v17,e17]
  | 38, _ => simp (config := {decide := true}) [v17,e17]
  | 39, _ => simp (config := {decide := true}) [v17,e17]
  | 40, _ => simp (config := {decide := true}) [v17,e17]
  | 41, _ => simp (config := {decide := true}) [v17,e17]
  | 42, _ => simp (config := {decide := true}) [v17,e17]
  | 43, _ => simp (config := {decide := true}) [v17,e17]
  | 44, _ => simp (config := {decide := true}) [v17,e17]
  | 45, _ => simp (config := {decide := true}) [v17,e17]
  | 46, _ => simp (config := {decide := true}) [v17,e17]
  | 47, _ => simp (config := {decide := true}) [v17,e17]
  | 48, _ => simp (config := {decide := true}) [v17,e17]
  | 49, _ => simp (config := {decide := true}) [v17,e17]
  | 50, _ => simp (config := {decide := true}) [v17,e17]
  | 51, _ => simp (config := {decide := true}) [v17,e17]
  | 52, _ => simp (config := {decide := true}) [v17,e17]
  | 53, _ => simp (config := {decide := true}) [v17,e17]
  | 54, _ => simp (config := {decide := true}) [v17,e17]
  | 55, _ => simp (config := {decide := true}) [v17,e17]
  | 56, _ => simp (config := {decide := true}) [v17,e17]
  | 57, _ => simp (config := {decide := true}) [v17,e17]
  | 58, _ => simp (config := {decide := true}) [v17,e17]
  | 59, _ => simp (config := {decide := true}) [v17,e17]
  | 60, _ => simp (config := {decide := true}) [v17,e17]
  | 61, _ => simp (config := {decide := true}) [v17,e17]
  | 62, _ => simp (config := {decide := true}) [v17,e17]
  | 63, _ => simp (config := {decide := true}) [v17,e17]
  | _+64, h => exact absurd h (by simp)

theorem fresh_flags {y : PlatformState}
    (h : ∃ old : Addr, old.extractLsb' 17 1 = 0 ∧
      y.cpu.RFLAGS = RunNmi.iretFlags old (SysTransition.sanitize 2)) :
    y.cpu.RFLAGS &&& 0x3f7fd5 = 0 := by
  obtain ⟨old,vm,eq⟩ := h
  rw [eq]
  exact iret_clean old vm

end Kernel.Proofs.Direct.ProcessLaunch
