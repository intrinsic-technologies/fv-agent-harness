import Kernel.Proofs.UserAccessRequest

namespace Kernel.Proofs.Direct.UserAccess
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option pp.maxSteps 450

variable [inst : Bindings] {n : Nat} {s : BusCpu} {a : Addr} {splitFlag : Bool}

theorem lineSize (h : Walk.PlatformControls inst) :
    1 ≤ inst.processor.config.Cache_Line_Size ∧ inst.processor.config.Cache_Line_Size ≤ 2048 := by
  obtain ⟨e,he,ep,_⟩ := h
  rw [ep]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,lo,hi,_⟩ := he.1
  exact ⟨lo,hi⟩

theorem cacheSplit (h : Walk.PlatformControls inst) (w : Width n) (a : Addr) :
    ∃ splitFlag, Is_Cache_Split_Access a n = .ok splitFlag := by
  obtain ⟨lo,hi⟩ := lineSize h
  have hv : (Config.Value.Cache_Line_Size.value : Int) = inst.processor.config.Cache_Line_Size := rfl
  unfold Is_Cache_Split_Access Config.Read.Cache_Line_Size Config.Check.Cache_Line_Size
  rw [hv]
  generalize inst.processor.config.Cache_Line_Size = c at lo hi
  have pos := w.bounds.1
  have hc : X86.Runtime.inRange c 1 2048 = true := by simp [inRange_eq,lo,hi]
  have hlt : (0 : Int) < c := by omega
  have endOk : 0 ≤ (a.toNat : Int) + ((n : Int) / 8) - 1 := by omega
  simp only [assert_of_true hc, assert_of_true (show decide (0 < c) = true by simp [hlt]),
    stdPositiveDivide_eq_pure (show (0 : Int) ≤ n by omega) (show (0 : Int) < 8 by decide),
    unsigned_eq, bind, pure, Except.bind, Except.pure,
    assert_of_true (show decide (0 ≤ ((a.toNat : Nat) : Int)) = true by simp),
    assert_of_true (decide_eq_true endOk),
    stdPositiveDivide_eq_pure (show (0 : Int) ≤ ((a.toNat : Nat) : Int) by omega) hlt,
    stdPositiveDivide_eq_pure endOk hlt]
  exact ⟨_,rfl⟩

def blocked (s : BusCpu) (flag : Bool) : Bool :=
  flag && (s.MEMORY_CONTROL.SPLIT_LOCK_DISABLE == 1)

theorem splitLock (s : BusCpu) (hs : Is_Cache_Split_Access a n = .ok splitFlag) :
    (Check_Split_Lock a n).run s =
      (if blocked s splitFlag then .error ac else .ok (),s) := by
  unfold Check_Split_Lock
  spec_bind_with (liftM_run_of_ok hs s)
  cases splitFlag
  · rfl
  · simp only [↓reduceIte]
    spec_bind_with (show (get : Walk.Action BusCpu).run s = (.ok s,s) from rfl)
    unfold blocked
    simp only [Bool.true_and]
    split <;> rfl

def mark (s : BusCpu) (flag : Bool) : BusCpu :=
  if flag then {s with Debug_Bus_Lock_Trap_Detected := true} else s

def trap (s : BusCpu) (enabled splitFlag : Bool) : Bool :=
  enabled && (s.IA32_DEBUGCTL.extractLsb' 2 1 == 1) && splitFlag

omit inst in
theorem trap_clear (s : BusCpu) (enabled splitFlag : Bool) (h : s.IA32_DEBUGCTL.extractLsb' 2 1 = 0) :
    trap s enabled splitFlag = false := by
  unfold trap
  rw [h]
  cases enabled <;> rfl

theorem busTrap (s : BusCpu) (cpl : s.CPL = 3) (hs : Is_Cache_Split_Access a n = .ok splitFlag)
    {enabled : Bool}
    (cp : Prelude.ReportsCPUFeature inst.processor s CPUID_BUS_LOCK_DETECT_Encoding enabled) :
    (Check_Bus_Lock_Trap a n .Memory_Type_Write_Back).run s =
      (.ok (),mark s (trap s enabled splitFlag)) := by
  have cpu : CPUID_BUS_LOCK_DETECT.run s = (.ok enabled,s) := readCPUIDFeature_run cp
  unfold Check_Bus_Lock_Trap
  spec_bind_with cpu
  cases enabled
  · rfl
  · simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
    spec_bind_with (show IA32_DEBUGCTL.BUS_LOCK_DETECT.run s =
      (.ok (s.IA32_DEBUGCTL.extractLsb' 2 1),s) from rfl)
    spec_bind_with (show (get : Walk.Action BusCpu).run s = (.ok s,s) from rfl)
    rw [cpl]
    unfold trap
    cases he : s.IA32_DEBUGCTL.extractLsb' 2 1 == 1
    · rfl
    · spec_bind_with (liftM_run_of_ok hs s)
      cases splitFlag <;> rfl

theorem Attempt.marked {i : Fin 16} {m : Ram} (h : Attempt inst m i s) (flag : Bool) :
    Attempt inst m i (mark s flag) := by
  cases flag
  · exact h
  · have hm := h.machine
    exact ⟨⟨⟨hm.cr0,hm.pat,hm.deft,hm.fixed,hm.base,hm.mask⟩,hm.env,
      hm.cr4,hm.nxe,hm.lme,hm.lma,hm.cr3⟩,h.root,h.frame⟩

end Kernel.Proofs.Direct.UserAccess
