import Kernel.Proofs.RunNmiAccess
import Kernel.Proofs.RunNmiEntry

namespace Kernel.Proofs.Direct.RunNmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {s : BusCpu}

theorem null_stack (ss : Segment) : Null_Segment ss = .ok (nullStack ss) := rfl

theorem assign_stack {ss : Segment} (h : ss.is_stack = some true)
    (mode : In64BitMode {s with SS := ss}) (sp : Addr) :
    (Update_Stack_Pointer ss sp).run s =
      (.ok (),{s with SS := ss, GPR := Vector.set s.GPR (gprIndex 4) sp}) := by
  have init : (Runtime.readInitialized ss.is_stack : Walk.Action Bool).run s =
      (.ok true,s) := by rw [h]; rfl
  unfold Update_Stack_Pointer
  spec_bind_with init
  spec_bind_rfl
  spec_bind_rfl
  spec_bind_with (stackAddressSize_run_of_stack {s with SS := ss} ss h mode)
  exact InterruptControl.set4 _ sp

theorem branch (s : BusCpu) (cs : Segment) (rip : Addr)
    (paging : Prelude.CR0.ProtectedModePaging s.CR0) (lma : s.IA32_EFER.LMA = 1) :
    (Branch_Far cs rip).run s =
      (.ok (),{s with
        CS := cs
        RIP := rip
        Branch_Taken := true
        CPL := Runtime.Unsigned (Segment_Selector.RPL cs.selector)}) := by
  unfold Branch_Far
  iterate 3 spec_bind_rfl
  spec_bind_with (currentMode_run {s with CS := cs, RIP := rip, Branch_Taken := true} paging lma)
  rfl

theorem checkCpl (s : BusCpu) (p : Int) (ok : 0 ≤ p ∧ p ≤ 3) :
    (Runtime.assert (Runtime.inRange p 0 3) : Walk.Action Unit).run s = (.ok (),s) := by
  have range : Runtime.inRange p 0 3 = true := by simp [Runtime.inRange,ok.1,ok.2]
  rw [assert_of_true range]
  rfl

variable [inst : Bindings]

theorem fred (hc : Access inst s) : CR4.FRED.run s = (.ok 0,s) := by
  change (Except.ok (ε := Runtime.Error X86.Exception) (CR4_Type.FRED s.CR4),s) = _
  rw [hc.machine.cr4]
  rfl

theorem cet (hc : Access inst s) : CR4.CET.run s = (.ok 0,s) := by
  change (Except.ok (ε := Runtime.Error X86.Exception) (CR4_Type.CET s.CR4),s) = _
  rw [hc.machine.cr4]
  rfl

theorem shadow (hc : Access inst s) (p : Int) (ok : 0 ≤ p ∧ p ≤ 3) :
    (CET.Is_Shadow_Stack_Enabled p).run s = (.ok false,s) := by
  unfold CET.Is_Shadow_Stack_Enabled
  spec_run [Runtime.assert => checkCpl s p ok, CR4.CET => cet hc]

theorem endbranch (hc : Access inst s) (p : Int) (ok : 0 ≤ p ∧ p ≤ 3) :
    (Is_End_Branch_Enabled p).run s = (.ok false,s) := by
  unfold Is_End_Branch_Enabled
  spec_run [Runtime.assert => checkCpl s p ok, CR4.CET => cet hc]

theorem limit (h : DescriptorRead.Tables s) :
    Is_Segment_Limit_Violation s.TR 0x2c 8 = .ok false := by
  have config : ∃ b, X86.Config.Read.Feature_4G_Limit_Treated_As_Flat_Segment
      (exception := Empty) = .ok b := ⟨_,rfl⟩
  obtain ⟨b,hb⟩ := config
  rw [h.tr]
  unfold Is_Segment_Limit_Violation
  rw [hb]
  cases b <;> rfl

end Kernel.Proofs.Direct.RunNmi
