import Harness.Proofs.Service.ElfBytes
import Harness.Proofs.ToolsArgsBytes

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Ops
open JobChannel.Startup
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ToolsArgs (Instruction)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]

variable {s t : X86.State σ}

theorem advance {i : Instruction σ} (pin : Slice image i.off i.raw)
    (mapped : Mapped image s) (ready : ReadyToStep s) (pre : i.pre s) :
    ∃ t, stepTo s t ∧ ReadyToStep t ∧ (i.effect s).Holds s t ∧
      t.external = (applyWrites s (i.effect s).writes).external := by
  have code := ServiceElf.slice_code mapped pin
  obtain ⟨t,h,r,e⟩ := i.step s ready code pre
  exact ⟨t,h,r,e,i.writes s ready code pre t h⟩

theorem actual {i : Instruction σ} (pin : Slice image i.off i.raw)
    (mapped : Mapped image s) (ready : ReadyToStep s) (pre : i.pre s) (step : stepTo s t) :
    ReadyToStep t ∧ (i.effect s).Holds s t ∧
    t.external = (applyWrites s (i.effect s).writes).external := by
  obtain ⟨u,h,r⟩ := advance pin mapped ready pre
  exact CoreTransfer.deterministic h step ▸ r

end JobChannel.HTTPS.Agent.ServiceElf.Ops
