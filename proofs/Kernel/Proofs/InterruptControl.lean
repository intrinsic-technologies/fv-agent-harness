import Kernel.Proofs.InterruptControlMode
import Kernel.Proofs.DescriptorReadGdt

namespace Kernel.Proofs.Direct.InterruptControl
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Layout
open Kernel.Proofs.Direct.DescriptorRead
open scoped X86.Machine.Hardware X86.Runtime.Syntax

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable [inst : Bindings] {s : BusCpu} {rip : Addr}

theorem check_low (hc : EntryCore inst s) (ip : rip.toNat < 2^32) :
    (Check_New_RIP kcs rip).run s = (.ok (),s) := by
  have can := (isCanonicalWrtPagingMode_zero_run s rip true).trans
    (hc.machine.canonical_low _ 1 (by decide) (by omega) true)
  unfold Check_New_RIP
  spec_bind_with (kcs_mode s hc.machine.lma)
  spec_bind_with can
  rfl

theorem check (hc : EntryCore inst s) (ip : inText rip) :
    (Check_New_RIP kcs rip).run s = (.ok (),s) :=
  check_low hc (by unfold inText at ip; omega)

theorem target_low (hc : EntryCore inst s) (ip : rip.toNat < 2^32) :
    (Emulate_Iret_Target_Check kcs rip true).run s = (.ok (),s) := by
  have la : X86.CR4.LA57.run s = (.ok (0#1),s) := by
    change (Except.ok (s.CR4.extractLsb' 12 1),s) = _
    rw [hc.machine.cr4]
    rfl
  unfold Emulate_Iret_Target_Check
  spec_bind_with la
  spec_bind_with (liftM_run_of_ok (isCanonicalWrtPosition48_run_of_low32 rip ip) s)
  rfl

theorem target (hc : EntryCore inst s) (ip : inText rip) :
    (Emulate_Iret_Target_Check kcs rip true).run s = (.ok (),s) :=
  target_low hc (by unfold inText at ip; omega)

theorem checkCS (hc : EntryCore inst s) :
    (Emulate_Stack_Return_CS_Check .IRET_Header 8).run s = (.ok (),s) := by
  unfold Emulate_Stack_Return_CS_Check
  spec_bind_rfl
  spec_bind_with (liftM_run_of_ok (show Is_Null_Segment_Selector 8 = .ok false from rfl) s)
  spec_bind_with (get_run s)
  rw [hc.priv]
  rfl

theorem loadStack (hc : EntryCore inst s) (h : Tables s) (hs : s.SS = kss) (flags : Addr) :
    (Load_Stack_Segment 0x10 s.SS 0 flags true).run s = (.ok kss,afterLinear s) := by
  have init : (X86.Runtime.readInitialized s.SS.is_stack : Walk.Action Bool).run s =
      (.ok true,s) := by rw [hc.stack]; rfl
  unfold Load_Stack_Segment
  spec_bind_rfl
  spec_bind_with init
  spec_bind_rfl
  spec_bind_with (mode hc)
  spec_bind_with (liftM_run_of_ok (show Is_Null_Segment_Selector 0x10 = .ok false from rfl) s)
  spec_bind_with (h.ss hc hs)
  rfl

theorem stackSegment (hc : EntryCore inst s) (h : Tables s) (hs : s.SS = kss) (flags : Addr) :
    (Iret_Load_Stack_Segment 0x10 0 flags).run s = (.ok kss,afterLinear s) := by
  unfold Iret_Load_Stack_Segment
  spec_bind_with (get_run s)
  refine Eq.trans (specM_bind_run _ _
    (specM_tryCatch_run _ _ (value := ⟨(),kss⟩) (t := afterLinear s) ?_)) ?_
  · spec_bind_with (get_run s)
    spec_bind_with (loadStack hc h hs flags)
    rfl
  · rfl

end Kernel.Proofs.Direct.InterruptControl
