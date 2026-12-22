import Kernel.Proofs.BlockedOriginBefore

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PipeRetry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition.Driver.Framed (Prefix entryFrame)
open NetRun.DenialVisit (RowLeaf)
set_option autoImplicit false
set_option maxRecDepth 8192

theorem ordinaryKeeps : OrdinaryKeeps := by
  intro w e sig b r o hw tick
  rcases tick with pre | leaf
  · refine ⟨(Prefix.passive (b := b) hw pre).1.priv,KeepsCount.ofFiles ?_⟩
    rcases pre with stub | dispatch
    · exact (entryFrame stub).mono fun _ hp => Registry.PC.Journal.kept_input (.inr hp)
    exact dispatch.1.1.1.files
  exact ⟨(RowLeaf.checked (b := b) hw leaf).2.priv,leaf.keepsCount⟩

end Kernel.Proofs.Direct.PipeRetry
