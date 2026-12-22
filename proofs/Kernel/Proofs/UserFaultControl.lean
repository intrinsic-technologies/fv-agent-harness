import Kernel.Proofs.InterruptControlMode
import Kernel.Proofs.DescriptorReadGdt

namespace Kernel.Proofs.Direct.UserFault
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.DescriptorRead
open scoped X86.Machine.Hardware X86.Runtime.Syntax

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option pp.structureInstances false

variable {s : BusCpu}

theorem load_kernel_code (cs : Segment) (stack : cs.is_stack = some false)
    (code : cs.is_code = some true) (data : cs.is_64bit_mode_data_segment = some false) :
    DescriptorRead.loaded cs 8 0x00af9b000000ffff = kcs := by
  unfold DescriptorRead.loaded
  rw [stack,code,data]
  rfl

theorem null_stack (ss : Segment) : Null_Segment ss = .ok (nullDataSegment ss) := rfl

theorem set_stack (cs : s.CS = kcs) (lma : s.IA32_EFER.LMA = 1)
    (ss : Segment) (stack : ss.is_stack = some true) (sp : Addr) :
    (Update_Stack_Pointer ss sp).run s =
      (.ok (),{s with SS := ss, GPR := Vector.set s.GPR (gprIndex 4) sp}) := by
  let t := {s with SS := ss}
  have init : (Runtime.readInitialized ss.is_stack : Walk.Action Bool).run s =
      (.ok true,s) := by rw [stack]; rfl
  have mode : In64BitMode t := in64BitMode_of_flatCode64
    (show FlatCode64 s.CS from cs ▸ kcs_flat) lma
  unfold Update_Stack_Pointer
  spec_bind_with init
  spec_bind_rfl
  spec_bind_rfl
  spec_bind_with (stackAddressSize_run_of_stack t ss stack mode)
  exact InterruptControl.set4 t sp

variable [inst : Bindings]

theorem mode (hc : Walk.Machine inst s) : Current_Mode.run s = (.ok .IA32e_Mode,s) :=
  currentMode_run s (Walk.supported hc.cr0).toProtectedModePaging hc.lma

theorem branch (hc : Walk.Machine inst s) (rip : Addr) :
    (Branch_Far kcs rip).run s =
      (.ok (),{s with CS := kcs, RIP := rip, Branch_Taken := true, CPL := 0}) := by
  let t := {s with CS := kcs, RIP := rip, Branch_Taken := true}
  have hm : Current_Mode.run t = (.ok .IA32e_Mode,t) :=
    currentMode_run t (Walk.supported hc.cr0).toProtectedModePaging hc.lma
  unfold Branch_Far
  iterate 3 spec_bind_rfl
  spec_bind_with hm
  spec_bind_with (get_run t)
  rw [show t.CS = kcs from rfl,show Segment_Selector.RPL kcs.selector = 0 by decide]
  rfl

theorem tss_limit (h : Tables s) (off : Addr) (which : off = 4 ∨ off = 0x24) :
    Is_Segment_Limit_Violation s.TR off 8 = .ok false := by
  have config : ∃ b, X86.Config.Read.Feature_4G_Limit_Treated_As_Flat_Segment
      (exception := Empty) = .ok b := ⟨_,rfl⟩
  obtain ⟨b,hb⟩ := config
  rw [h.tr]
  unfold Is_Segment_Limit_Violation
  rw [hb]
  rcases which with rfl | rfl <;> cases b <;> rfl

theorem user_control (hc : Walk.Machine inst s) (ring : s.CPL = 3) :
    (get : Walk.Action BusCpu).run s =
      (.ok {s with CPL := 3, IA32_EFER := {s.IA32_EFER with LMA := 1}},s) := by
  rw [← ring,← hc.lma]
  rfl

theorem stack_switch (hc : Walk.Machine inst s) (ring : s.CPL = 3) (h : Tables s)
    (read : (Logical_Mem_Read s.TR 4 64 .Memory_Read .Normal_Alignment false).run s =
      (.ok (0x1240000 : Addr),dataAccess s "load")) :
    (Stack_Switch kcs 1).run s =
      (.ok (nullDataSegment s.SS,0x1240000),dataAccess s "load") := by
  have off : Std.Bits.Add_int (n := 64) 0 4 = .ok 4 := rfl
  unfold Stack_Switch
  spec_bind_rfl
  spec_bind_with (user_control hc ring)
  spec_bind_with (get_run s)
  spec_bind_with (liftM_run_of_ok off s)
  spec_bind_with (liftM_run_of_ok (tss_limit h 4 (.inl rfl)) s)
  spec_bind_with (get_run s)
  spec_bind_with (liftM_run_of_ok off s)
  spec_bind_with read
  spec_bind_with (get_run (dataAccess s "load"))
  spec_bind_with (liftM_run_of_ok (null_stack s.SS) (dataAccess s "load"))
  dsimp only
  rw [show Segment_Selector.RPL kcs.selector = 0 by decide]
  rw [show (nullDataSegment s.SS).selector = 0 from rfl,
    show Segment_Selector.setRPL 0 0 = 0 by decide]
  rfl

theorem check_pc (hc : Walk.Machine inst s) (rip : Addr) (low : rip.toNat < 2^32) :
    (Check_New_RIP kcs rip).run s = (.ok (),s) := by
  have can := (isCanonicalWrtPagingMode_zero_run s rip true).trans
    (hc.canonical_low _ 1 (by decide) (by omega) true)
  unfold Check_New_RIP
  spec_bind_with (kcs_mode s hc.lma)
  spec_bind_with can
  rfl

theorem fred (hc : Walk.Machine inst s) : CR4.FRED.run s = (.ok 0,s) := by
  change (Except.ok (ε := Runtime.Error X86.Exception) (CR4_Type.FRED s.CR4),s) = _
  rw [hc.cr4]; rfl

private theorem cet (hc : Walk.Machine inst s) : CR4.CET.run s = (.ok 0,s) := by
  change (Except.ok (ε := Runtime.Error X86.Exception) (CR4_Type.CET s.CR4),s) = _
  rw [hc.cr4]; rfl

theorem shadow0 (hc : Walk.Machine inst s) :
    (CET.Is_Shadow_Stack_Enabled 0).run s = (.ok false,s) := by
  unfold CET.Is_Shadow_Stack_Enabled
  spec_run [CR4.CET => cet hc]

theorem shadow3 (hc : Walk.Machine inst s) :
    (CET.Is_Shadow_Stack_Enabled 3).run s = (.ok false,s) := by
  unfold CET.Is_Shadow_Stack_Enabled
  spec_run [CR4.CET => cet hc]

theorem endbranch (hc : Walk.Machine inst s) :
    (Is_End_Branch_Enabled 0).run s = (.ok false,s) := by
  unfold Is_End_Branch_Enabled
  spec_run [CR4.CET => cet hc]

end Kernel.Proofs.Direct.UserFault
