import Harness.Proofs.ProcessFileBytesSpec
import Kernel.Proofs.ProcessFileBytesSpec

namespace Harness.Proofs.ProcessToolFiles
open Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.Direct.ProcessFileBytes
open Harness.Spec.Headline.ToolIO JobChannel.HTTPS.Agent
set_option autoImplicit false

def VectorBytesAtCuts : Prop :=
  ∀ (r : KernelRun) {i t p o u pos}, r.Covered t → nr r.state i = 3 →
    Hit r.state i t p o u pos → pos < Files.size (fsRam r t) u →
    Written r i t p u pos (Files.byte (fsRam r t) u pos)

end Harness.Proofs.ProcessToolFiles
