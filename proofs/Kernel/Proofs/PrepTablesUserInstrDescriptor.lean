import Kernel.Proofs.PrepTablesUserInstrOutcome

namespace Kernel.Proofs.Direct.UserInstr.Selector
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Statement
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable [inst : Bindings] {s t : BusCpu} {i : Fin 16}

theorem Source.transfer (h : Source inst i s) (eq : fixedPart t = fixedPart s)
    (mem : t.external.ram = s.external.ram) : Source inst i t := by
  have hf : Frame (UserState.Reads i) s.external.ram t.external.ram := mem.symm ▸ Frame.refl _
  exact ⟨h.hw.transfer eq hf,(congrArg (·.LDTR) eq).trans h.ldtr,mem.symm ▸ h.gap⟩

theorem descriptor_cases (i : Fin 16) (sel : Segment_Selector) (seg : Segment) :
    (Is_Null_Segment_Selector sel = .ok true ∧ ∀ s, Source inst i s →
      (Load_Segment_Descriptor sel seg false).run s = (.ok (nullDataSegment seg),s)) ∨
    (Is_Null_Segment_Selector sel = .ok false ∧ ¬ Allowed sel ∧ ∀ s, Source inst i s →
      (Load_Segment_Descriptor sel seg false).run s = (.error (gp sel),s)) ∨
    (Is_Null_Segment_Selector sel = .ok false ∧ Allowed sel ∧ ∀ s, Source inst i s →
      (Load_Segment_Descriptor sel seg false).run s =
        (.ok (DescriptorRead.loaded seg sel (value sel)),DescriptorRead.afterLinear s)) := by
  rcases null_cases sel with null|nn
  · refine .inl ⟨null,?_⟩
    intro s _
    unfold Load_Segment_Descriptor
    spec_bind_with (liftM_run_of_ok null s)
    rfl
  by_cases ok : Allowed sel
  · exact .inr (.inr ⟨nn,ok,fun _ h => load h.hw h.gap sel seg nn ok.1 ok.2⟩)
  · exact .inr (.inl ⟨nn,ok,fun _ h => rejected h.hw h.ldtr seg nn ok⟩)

end Kernel.Proofs.Direct.UserInstr.Selector
