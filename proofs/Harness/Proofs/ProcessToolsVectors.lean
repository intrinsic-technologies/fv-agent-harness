import X86Proofs.Step.ReadyToStep

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace JobChannel.HTTPS.Agent.ProcessTools
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs

theorem vectorsReady {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] {src : X86.State σ} (ok : ReadyToStep src)
    (v : Vector (BitVec 512) 32) (mx : BitVec 32)
    (same : v.map xmmClear = src.ZMM.map xmmClear) :
    ReadyToStep {src with ZMM := v, MXCSR := mx} := by
  have fixed : fixedPart {src with ZMM := v, MXCSR := mx} = fixedPart src := by
    unfold fixedPart
    dsimp only
    rw [same]
    rfl
  exact ok.of_fixedPart fixed (Eq.refl src.external)

end JobChannel.HTTPS.Agent.ProcessTools
