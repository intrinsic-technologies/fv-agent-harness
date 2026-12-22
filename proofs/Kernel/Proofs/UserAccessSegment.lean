import Kernel.Proofs.UserAccessOrdinary
import Kernel.Proofs.UserInstrFull
import Kernel.Proofs.SysTransitionReturn
import X86Proofs.Step.Memory

namespace Kernel.Proofs.Direct.UserAccess
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {s : BusCpu} {c : Instruction_Context}

theorem dataFlat {seg : Segment} (h : Ordinary seg) (role : UserInstr.Role seg false)
    (off : Addr) : SegmentOK seg off off :=
  h.flat (by rw [role.code]; rfl) (by rw [role.stack]; rfl) role.data off

theorem dataBased {seg : Segment} (h : Ordinary seg) (role : UserInstr.Role seg true)
    (base : ∃ a, Get_Segment_Base seg = .ok a) (off : Addr) :
    SegmentOK seg off (segBase seg + off) := by
  obtain ⟨a,eq⟩ := base
  have b : segBase seg = a := by unfold segBase; rw [eq]
  rw [b]
  exact h.based (by rw [role.code]; rfl) (by rw [role.stack]; rfl) role.data eq off

theorem explicitSegment (h : OrdinaryData s) (roles : UserInstr.Segments s)
    (ctx : UserInstr.Prefix.Context s c) (off : Addr) :
    ∃ a, SegmentOK c.segment off a := by
  rcases ctx.2.2 with ds | fs | gs
  · rw [ds]
    exact ⟨_,dataFlat h.ds roles.dsRole off⟩
  · rw [fs]
    exact ⟨_,dataBased h.fs roles.fsRole roles.fsBase off⟩
  · rw [gs]
    exact ⟨_,dataBased h.gs roles.gsRole roles.gsBase off⟩

theorem effective (h : OrdinaryData s) (roles : UserInstr.Segments s)
    (ctx : UserInstr.Prefix.Context s c) {seg : Segment} (code : seg.is_code.isSome)
    (mode : seg.is_64bit_mode_data_segment.isSome) (stack : seg.is_stack.isSome) (off : Addr) :
    Get_Effective_Segment c seg = .ok (effSegment c seg) ∧
    ∃ a, SegmentOK (effSegment c seg) off a := by
  refine ⟨getEffectiveSegment_run_eff c seg ctx.1.1,?_⟩
  unfold effSegment
  split
  · exact explicitSegment h roles ctx off
  · exact ⟨off,nullSegment seg code mode stack off⟩

theorem effectiveDS (h : OrdinaryData s) (roles : UserInstr.Segments s)
    (ctx : UserInstr.Prefix.Context s c) (off : Addr) :
    ∃ a, SegmentOK (effSegment c s.DS) off a :=
  (effective h roles ctx roles.dsCode roles.dsData (by rw [roles.dsRole.stack]; rfl) off).2

theorem effectiveSS (h : OrdinaryData s) (roles : UserInstr.Segments s)
    (ctx : UserInstr.Prefix.Context s c) (fields : UserInstr.UserFields s)
    (code : s.SS.is_code.isSome) (mode : s.SS.is_64bit_mode_data_segment.isSome) (off : Addr) :
    ∃ a, SegmentOK (effSegment c s.SS) off a :=
  (effective h roles ctx code mode (by rw [fields.stack]; rfl) off).2

theorem effectiveMoffs (h : OrdinaryData s) (roles : UserInstr.Segments s)
    (ctx : UserInstr.Prefix.Context s c) (off : Addr) :
    ∃ a, SegmentOK (effSegment c c.segment) off a := by
  obtain ⟨_,access⟩ := explicitSegment h roles ctx off
  have mode : c.segment.is_64bit_mode_data_segment.isSome := by
    rcases ctx.2.2 with ds | fs | gs
    · rw [ds,roles.dsRole.data]; rfl
    · rw [fs,roles.fsRole.data]; rfl
    · rw [gs,roles.gsRole.data]; rfl
  exact (effective h roles ctx access.code mode access.stack off).2

end Kernel.Proofs.Direct.UserAccess
