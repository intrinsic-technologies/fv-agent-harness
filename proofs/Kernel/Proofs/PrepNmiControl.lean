import Kernel.Proofs.PrepNmiRead
import Kernel.Proofs.InterruptControlMode

namespace Kernel.Proofs.Direct.PrepNmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open DescriptorRead (kss ktr)
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.PrepRam X86.Runtime.Syntax

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {early : Bool} {s : Cpu}

private theorem retain_privilege (s : Cpu) (cs : s.CS = kcs) (priv : s.CPL = 0) :
    (do let t ← get
        X86.CPL.assign (X86.Runtime.Unsigned (Segment_Selector.RPL t.CS.selector)) :
      Action Unit).run s = (.ok (),s) := by
  spec_bind_with (get_run s)
  rw [cs]
  change (X86.CPL.assign 0).run s = _
  rw [← priv]
  rfl

variable [inst : Bindings] {rip : Addr}

theorem mode (hc : PrepRam.Core inst s) : Current_Mode.run s = (.ok .IA32e_Mode,s) :=
  currentMode_run s (by rw [hc.machine.cr0]; exact ⟨rfl,rfl⟩) hc.machine.lma

theorem branch (hc : PrepRam.Core inst s) (rip : Addr) :
    (Branch_Far kcs rip).run s = (.ok (),{s with RIP := rip, Branch_Taken := true}) := by
  have same : PrepRam.Core inst {s with RIP := rip, Branch_Taken := true} := hc.transfer_eq rfl rfl
  rw [← hc.cs]
  unfold Branch_Far
  iterate 3 spec_bind_rfl
  spec_bind_with (mode same)
  exact retain_privilege _ same.cs same.priv

theorem stack (hc : PrepRam.Core inst s) (hs : s.SS = kss) (sp : Addr) :
    (Update_Stack_Pointer s.SS sp).run s =
      (.ok (),{s with GPR := Vector.set s.GPR (gprIndex 4) sp}) := by
  have init : (X86.Runtime.readInitialized s.SS.is_stack : Action Bool).run s =
      (.ok true,s) := by rw [hs]; rfl
  have flat := in64BitMode_of_flatCode64 (show FlatCode64 s.CS from hc.cs ▸ kcs_flat)
    hc.machine.lma
  unfold Update_Stack_Pointer
  spec_bind_with init
  spec_bind_rfl
  spec_bind_rfl
  spec_bind_with (stackAddressSize_run_of_stack s _ hc.stack flat)
  exact InterruptControl.set4 s sp

theorem check_low (hc : PrepRam.Core inst s) (ip : rip.toNat < 2^32) :
    (Check_New_RIP kcs rip).run s = (.ok (),s) := by
  have can := (isCanonicalWrtPagingMode_zero_run s rip true).trans
    (hc.machine.canonical_low _ 1 (by decide) (by omega) true)
  unfold Check_New_RIP
  spec_bind_with (kcs_mode s hc.machine.lma)
  spec_bind_with can
  rfl

theorem check (hc : PrepRam.Core inst s) (ip : inText rip) :
    (Check_New_RIP kcs rip).run s = (.ok (),s) :=
  check_low hc (by unfold inText at ip; omega)

theorem target_low (hc : PrepRam.Core inst s) (ip : rip.toNat < 2^32) :
    (Emulate_Iret_Target_Check kcs rip true).run s = (.ok (),s) := by
  have la : X86.CR4.LA57.run s = (.ok (0#1),s) := by
    change (Except.ok (s.CR4.extractLsb' 12 1),s) = _
    rw [hc.machine.cr4]
    rfl
  unfold Emulate_Iret_Target_Check
  spec_bind_with la
  spec_bind_with (liftM_run_of_ok (isCanonicalWrtPosition48_run_of_low32 rip ip) s)
  rfl

theorem target (hc : PrepRam.Core inst s) (ip : inText rip) :
    (Emulate_Iret_Target_Check kcs rip true).run s = (.ok (),s) :=
  target_low hc (by unfold inText at ip; omega)

theorem checkCS (hc : PrepRam.Core inst s) :
    (Emulate_Stack_Return_CS_Check .IRET_Header 8).run s = (.ok (),s) := by
  unfold Emulate_Stack_Return_CS_Check
  spec_bind_rfl
  spec_bind_with (liftM_run_of_ok (show Is_Null_Segment_Selector 8 = .ok false from rfl) s)
  spec_bind_with (get_run s)
  rw [hc.priv]
  rfl

theorem loadStack (hc : PrepRam.Core inst s) (h : Tables early s) (hs : s.SS = kss) (flags : Addr) :
    (Load_Stack_Segment 0x10 s.SS 0 flags true).run s = (.ok kss,afterLinear s) := by
  have init : (X86.Runtime.readInitialized s.SS.is_stack : Action Bool).run s =
      (.ok true,s) := by rw [hc.stack]; rfl
  unfold Load_Stack_Segment
  spec_bind_rfl
  spec_bind_with init
  spec_bind_rfl
  spec_bind_with (mode hc)
  spec_bind_with (liftM_run_of_ok (show Is_Null_Segment_Selector 0x10 = .ok false from rfl) s)
  spec_bind_with (h.ss hc hs)
  rfl

theorem stackSegment (hc : PrepRam.Core inst s) (h : Tables early s) (hs : s.SS = kss) (flags : Addr) :
    (Iret_Load_Stack_Segment 0x10 0 flags).run s = (.ok kss,afterLinear s) := by
  unfold Iret_Load_Stack_Segment
  spec_bind_with (get_run s)
  refine Eq.trans (specM_bind_run _ _
    (specM_tryCatch_run _ _ (value := ⟨(),kss⟩) (t := afterLinear s) ?_)) ?_
  · spec_bind_with (get_run s)
    spec_bind_with (loadStack hc h hs flags)
    rfl
  · rfl

theorem fred (hc : PrepRam.Core inst s) : CR4.FRED.run s = (.ok 0,s) := by
  change (Except.ok (ε := Runtime.Error X86.Exception) (CR4_Type.FRED s.CR4),s) = _
  rw [hc.machine.cr4]; rfl

theorem cet (hc : PrepRam.Core inst s) : CR4.CET.run s = (.ok 0,s) := by
  change (Except.ok (ε := Runtime.Error X86.Exception) (CR4_Type.CET s.CR4),s) = _
  rw [hc.machine.cr4]; rfl

theorem shadow (hc : PrepRam.Core inst s) :
    (CET.Is_Shadow_Stack_Enabled 0).run s = (.ok false,s) := by
  unfold CET.Is_Shadow_Stack_Enabled
  spec_run [CR4.CET => cet hc]

theorem endbranch (hc : PrepRam.Core inst s) :
    (Is_End_Branch_Enabled 0).run s = (.ok false,s) := by
  unfold Is_End_Branch_Enabled
  spec_run [CR4.CET => cet hc]

end Kernel.Proofs.Direct.PrepNmi
