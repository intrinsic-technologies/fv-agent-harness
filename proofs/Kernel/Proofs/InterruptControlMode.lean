import Kernel.Proofs.DescriptorReadLinear

namespace Kernel.Proofs.Direct.InterruptControl
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Layout
open Kernel.Proofs.Direct.DescriptorRead
open scoped X86.Machine.Hardware X86.Runtime.Syntax

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {σ : Type}

theorem set4 (s : X86.State σ) (sp : Addr) :
    (X86.GPR.set 4 sp : X86.Runtime.SpecM X86.Exception (X86.State σ) Unit).run s =
      (.ok (),{s with GPR := Vector.set s.GPR (gprIndex 4) sp}) := rfl

private theorem retain_privilege (s : BusCpu) (cs : s.CS = kcs) (priv : s.CPL = 0) :
    (do let t ← get
        X86.CPL.assign (X86.Runtime.Unsigned (Segment_Selector.RPL t.CS.selector)) :
      Walk.Action Unit).run s = (.ok (),s) := by
  spec_bind_with (get_run s)
  rw [cs]
  change (X86.CPL.assign 0).run s = _
  rw [← priv]
  rfl

variable [inst : Bindings] {s : BusCpu}

theorem mode (hc : EntryCore inst s) : Current_Mode.run s = (.ok .IA32e_Mode,s) :=
  currentMode_run s (by rw [hc.machine.cr0]; exact ⟨rfl,rfl⟩) hc.machine.lma

theorem branch (hc : EntryCore inst s) (rip : Addr) :
    (Branch_Far kcs rip).run s = (.ok (),{s with RIP := rip, Branch_Taken := true}) := by
  have same : EntryCore inst {s with RIP := rip, Branch_Taken := true} := hc.transfer_eq rfl rfl
  rw [← hc.cs]
  unfold Branch_Far
  iterate 3 spec_bind_rfl
  spec_bind_with (mode same)
  exact retain_privilege _ same.cs same.priv

theorem stack (hc : EntryCore inst s) (hs : s.SS = kss) (sp : Addr) :
    (Update_Stack_Pointer s.SS sp).run s =
      (.ok (),{s with GPR := Vector.set s.GPR (gprIndex 4) sp}) := by
  have init : (X86.Runtime.readInitialized s.SS.is_stack : Walk.Action Bool).run s =
      (.ok true,s) := by rw [hs]; rfl
  have flat := in64BitMode_of_flatCode64 (show FlatCode64 s.CS from hc.cs ▸ kcs_flat)
    hc.machine.lma
  unfold Update_Stack_Pointer
  spec_bind_with init
  spec_bind_rfl
  spec_bind_rfl
  spec_bind_with (stackAddressSize_run_of_stack s _ hc.stack flat)
  exact set4 s sp

end Kernel.Proofs.Direct.InterruptControl
