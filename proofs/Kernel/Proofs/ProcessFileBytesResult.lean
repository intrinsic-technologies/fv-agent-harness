import Kernel.Proofs.ProcessFileBytesRows
import Kernel.Proofs.AssemblyRow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open Assembly.Slice (AnswerStop)
set_option autoImplicit false

def Published (s : TraceStates) (i t : Nat) : Prop :=
  Files.Applied s i t ∧
  ∀ u, ∀ pos < Files.size (s t).cpu.external u,
    Files.generation (s i).cpu.external u = Files.generation (s t).cpu.external u ∧
      ((∀ p o, ¬ Hit s i t p o u pos) → Stable s i t u pos)

end Kernel.Proofs.Direct.ProcessFileBytes
