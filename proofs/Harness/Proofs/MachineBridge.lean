import Kernel.Spec.Machine.Model
import Harness.Proofs.Startup.Gate
import X86Proofs.Step.Address
import X86Proofs.Step.StackModel

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace Harness.Proofs.MachineBridge

open X86 X86.Machine X86.UserProcess X86.Helpers
open Kernel.Spec.Machine

section Helpers

variable {σ : Type}

theorem stackPtr_eq (s : X86.State σ) :
    Kernel.Spec.Machine.stackPtr s = X86Proofs.stackPtr s := rfl

theorem pushAddr_eq (s : X86.State σ) :
    Kernel.Spec.Machine.pushAddr s = X86Proofs.pushAddr s := rfl

theorem flatCode64_iff (seg : Segment) :
    Kernel.Spec.Machine.FlatCode64 seg ↔ X86Proofs.FlatCode64 seg :=
  ⟨fun h => ⟨h.is64Bit, h.linear⟩, fun h => ⟨h.is64Bit, h.linear⟩⟩

theorem cpuReady_iff (s : X86.State σ) :
    Kernel.Spec.Machine.CpuReady s ↔ X86Proofs.CpuReady s :=
  ⟨fun h => ⟨(flatCode64_iff _).mp h.cs, h.efer, h.cr4, h.debug, h.aet⟩,
   fun h => ⟨(flatCode64_iff _).mpr h.cs, h.efer, h.cr4, h.debug, h.aet⟩⟩

theorem decoderFeatures_iff [Bindings] (s : X86.State σ) :
    Kernel.Spec.Machine.DecoderFeatures s ↔ X86Proofs.DecoderFeatures s :=
  ⟨fun h => ⟨h.lzcnt, h.mmx, h.sse, h.sse2, h.cetSS, h.cmpxchg16b⟩,
   fun h => ⟨h.lzcnt, h.mmx, h.sse, h.sse2, h.cetSS, h.cmpxchg16b⟩⟩

end Helpers

section Models

variable {σ : Type} [PhysicalMemory σ]

variable [Bindings] [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]

theorem stepTo_iff (s t : X86.State σ) :
    Kernel.Spec.Machine.stepTo s t ↔ JobChannel.Startup.stepTo s t :=
  Iff.rfl

theorem steps_iff (s t : X86.State σ) (n : Nat) :
    Kernel.Spec.Machine.Steps s t n ↔ JobChannel.Gate.Steps s t n := by
  constructor
  · intro h
    induction h with
    | zero _ => exact .nil _
    | succ st _ ih => exact .cons st ih
  · intro h
    induction h with
    | nil _ => exact .zero _
    | cons st _ ih => exact .succ st ih

end Models

end Harness.Proofs.MachineBridge
