import Kernel.Proofs.UserInstrFarReturnsIretLift
import Kernel.Proofs.UserInstrFarReturnsIretReads

namespace Kernel.Proofs.Direct.UserInstr.Iret
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Statement
open scoped X86.Machine.Hardware X86.Runtime.Syntax
open Branch GroupFive UserAccess
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false
set_option linter.unusedSimpArgs false

variable {t : BusCpu} {sel : Segment_Selector}

theorem csRun_null (null : Is_Null_Segment_Selector sel = .ok true) :
    (Emulate_Stack_Return_CS_Check .IRET_Header sel).run t = (.error (Selector.fault 0),t) := by
  unfold Emulate_Stack_Return_CS_Check
  spec_bind_rfl
  spec_bind_with (liftM_run_of_ok null t)
  rfl

theorem csRun_low (user : t.CPL = 3) (nn : Is_Null_Segment_Selector sel = .ok false)
    (low : Runtime.Unsigned (Segment_Selector.RPL sel) < 3) :
    (Emulate_Stack_Return_CS_Check .IRET_Header sel).run t = (.error (Selector.gp sel),t) := by
  have cpl : (get : Walk.Action BusCpu).run t = (.ok t,t) := rfl
  unfold Emulate_Stack_Return_CS_Check
  spec_bind_rfl
  spec_bind_with (liftM_run_of_ok nn t)
  spec_bind_rfl
  spec_bind_with cpl
  rw [user]
  have hd : decide (Runtime.Unsigned (Segment_Selector.RPL sel) < 3) = true :=
    decide_eq_true low
  revert hd
  generalize decide (Runtime.Unsigned (Segment_Selector.RPL sel) < 3) = b
  intro hd
  subst hd
  rfl

theorem csRun_pass (user : t.CPL = 3) (nn : Is_Null_Segment_Selector sel = .ok false)
    (high : ¬ Runtime.Unsigned (Segment_Selector.RPL sel) < 3) :
    (Emulate_Stack_Return_CS_Check .IRET_Header sel).run t = (.ok (),t) := by
  have cpl : (get : Walk.Action BusCpu).run t = (.ok t,t) := rfl
  unfold Emulate_Stack_Return_CS_Check
  spec_bind_rfl
  spec_bind_with (liftM_run_of_ok nn t)
  spec_bind_rfl
  spec_bind_with cpl
  rw [user]
  have hd : decide (Runtime.Unsigned (Segment_Selector.RPL sel) < 3) = false :=
    decide_eq_false high
  revert hd
  generalize decide (Runtime.Unsigned (Segment_Selector.RPL sel) < 3) = b
  intro hd
  subst hd
  rfl

def codeKnown (v : Addr) : Bool :=
  match Is_Code_Segment (FarReturns.bareSeg v) with
  | .ok _ => true
  | .error _ => false

theorem codeKnown_table {v : Addr}
    (hv : v = 0x00af9b000000ffff ∨ v = 0x00cf93000000ffff ∨ v = 0x00cf13000000ffff ∨
      v = 0x00cff3000000ffff ∨ v = 0x00affb000000ffff ∨ v = 0x01008b2020002068 ∨ v = 0) :
    codeKnown v = true := by
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem codeCases {seg : Segment} {sel : Segment_Selector} {v : Addr}
    (hv : v = 0x00af9b000000ffff ∨ v = 0x00cf93000000ffff ∨ v = 0x00cf13000000ffff ∨
      v = 0x00cff3000000ffff ∨ v = 0x00affb000000ffff ∨ v = 0x01008b2020002068 ∨ v = 0) :
    ∃ cc, Is_Code_Segment (DescriptorRead.loaded seg sel v) = .ok cc := by
  have ed : (DescriptorRead.loaded seg sel v).descriptor = (FarReturns.bareSeg v).descriptor := rfl
  have e : Is_Code_Segment (DescriptorRead.loaded seg sel v) =
      Is_Code_Segment (FarReturns.bareSeg v) := by
    simp only [Is_Code_Segment,ed]
  have k := codeKnown_table hv
  unfold codeKnown at k
  rw [e]
  cases h : Is_Code_Segment (FarReturns.bareSeg v) with
  | error _ => rw [h] at k; cases k
  | ok cc => exact ⟨cc,rfl⟩

theorem lengthRun (seg : Segment) (sel : Segment_Selector) (v : Addr) (u : BusCpu) :
    (Segment_Descriptor.L.partial (DescriptorRead.loaded seg sel v).descriptor :
        Walk.Action (BitVec 1)).run u = (.ok (v.extractLsb' 53 1),u) ∧
      (Segment_Descriptor.D.partial (DescriptorRead.loaded seg sel v).descriptor :
        Walk.Action (BitVec 1)).run u = (.ok (v.extractLsb' 54 1),u) := by
  constructor
  · simp only [DescriptorRead.loaded,Segment_Descriptor.L.partial,readSlice_ofValue]
    rfl
  · simp only [DescriptorRead.loaded,Segment_Descriptor.D.partial,readSlice_ofValue]
    rfl

variable [inst : Bindings] {i : Fin 16}

theorem codeReject (i : Fin 16) {w : Int} (width : w = 16 ∨ w = 32 ∨ w = 64)
    (sel : Segment_Selector) (hne : sel ≠ 0x2b) (rip : Addr) (flags : RFLAGS_Type) (rsp : Addr) :
    ∃ e b, UserAccess.DataFault e ∧ ∀ t, Selector.Source inst i t →
      (Iret_Protected_Or_IA32e_Mode w sel rip flags rsp).run t = (.error e,Selector.shift b t) := by
  rcases Selector.null_cases sel with null | nn
  · refine ⟨Selector.fault 0,false,FarReturns.grantGpFault,fun t src => ?_⟩
    have m := in64BitMode_of_flatCode64 src.hw.flat src.hw.machine.lma
    rcases width with rfl | rfl | rfl
    all_goals
      unfold Iret_Protected_Or_IA32e_Mode
      spec_bind_with m
      spec_bind_rfl
      spec_bind_rfl
      exact specM_bind_run_error _ _ (csRun_null null)
  by_cases low : Runtime.Unsigned (Segment_Selector.RPL sel) < 3
  · refine ⟨Selector.gp sel,false,selectorError sel,fun t src => ?_⟩
    have m := in64BitMode_of_flatCode64 src.hw.flat src.hw.machine.lma
    rcases width with rfl | rfl | rfl
    all_goals
      unfold Iret_Protected_Or_IA32e_Mode
      spec_bind_with m
      spec_bind_rfl
      spec_bind_rfl
      exact specM_bind_run_error _ _ (csRun_low src.hw.cpl nn low)
  by_cases ok : Selector.Allowed sel
  rotate_left
  · refine ⟨Selector.gp sel,false,selectorError sel,fun t src => ?_⟩
    have m := in64BitMode_of_flatCode64 src.hw.flat src.hw.machine.lma
    have rej := Selector.rejected src.hw src.ldtr t.CS nn ok
    rcases width with rfl | rfl | rfl
    all_goals
      unfold Iret_Protected_Or_IA32e_Mode
      spec_bind_with m
      spec_bind_rfl
      spec_bind_rfl
      spec_bind_with (csRun_pass src.hw.cpl nn low)
      spec_bind_with (get_run t)
      exact specM_bind_run_error _ _ rej
  obtain ⟨bv,valid,grant⟩ := FarReturns.validCases (seg := RunNmi.ucs) (sel := sel)
    (Selector.values nn ok) (Segment_Selector.RPL sel)
  rcases grant with bad | ⟨val,rpl⟩
  rotate_left
  · exact absurd ((userSelector ok val).same (by rw [rpl]; rfl)) hne
  have bf : bv = false := by
    cases bv
    · rfl
    · rw [decide_eq_false low] at bad
      exact absurd bad (by decide)
  subst bf
  refine ⟨Selector.gp sel,true,selectorError sel,fun t src => ?_⟩
  have m := in64BitMode_of_flatCode64 src.hw.flat src.hw.machine.lma
  have load : (Load_Segment_Descriptor sel t.CS false).run t =
      (.ok (DescriptorRead.loaded t.CS sel (Selector.value sel)),DescriptorRead.afterLinear t) := by
    rcases Selector.descriptor_cases (inst := inst) i sel t.CS with
      ⟨null,_⟩ | ⟨_,bad,_⟩ | ⟨_,_,good⟩
    · rw [nn] at null; cases null
    · exact absurd ok bad
    · exact good t src
  let cs := DescriptorRead.loaded t.CS sel (Selector.value sel)
  let u := DescriptorRead.afterLinear t
  have valid' : Is_Valid_Code_Segment cs (Runtime.Unsigned (Segment_Selector.RPL sel)) = .ok false :=
    (FarReturns.validAt (cs := cs) (t := DescriptorRead.loaded RunNmi.ucs sel (Selector.value sel))
      rfl _).trans valid
  obtain ⟨cc,hc⟩ := codeCases (seg := t.CS) (sel := sel) (Selector.values nn ok)
  obtain ⟨hl,hd⟩ := lengthRun t.CS sel (Selector.value sel) u
  rcases width with rfl | rfl | rfl
  all_goals
    unfold Iret_Protected_Or_IA32e_Mode
    spec_bind_with m
    spec_bind_rfl
    spec_bind_rfl
    spec_bind_with (csRun_pass src.hw.cpl nn low)
    spec_bind_with (get_run t)
    spec_bind_with load
    spec_bind_with (liftM_run_of_ok hc u)
    spec_bind_with (liftM_run_of_ok valid' u)
    spec_bind_with hl
    spec_bind_with hd
    cases cc <;> rfl

end Kernel.Proofs.Direct.UserInstr.Iret
