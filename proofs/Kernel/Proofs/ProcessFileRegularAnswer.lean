import Kernel.Proofs.ProcessFileRegularState
import Kernel.Proofs.RunGuardAnswerPick

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open RunGuardCold (AnswerReady)
open Assembly.Slice (UserResources)
set_option autoImplicit false

def AfterAnswer (P : Ram → Prop) : Prop :=
  ∀ {w e sig b j i r m x l}, PhysicalEntry LiveQueueVisits w e sig b j i →
    AnswerReady w e sig b (UserResources w) i r m x →
    CoveredPrefix e sig b l → NextUser (traceWith e sig b) j l → j < m → m ≤ l →
    P x.cpu.external → P (traceWith e sig b l).cpu.external

end Kernel.Proofs.Direct.ProcessFiles.Regular
