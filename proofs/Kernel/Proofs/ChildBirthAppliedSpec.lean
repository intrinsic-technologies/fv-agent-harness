import Kernel.Proofs.ProcessFilesReply

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 520000
namespace Kernel.Proofs.Direct.ChildBirth
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (IssuedCall)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open Assembly.Slice (UserResources)
open RunGuardCold (AnswerReady)

def AppliedRoute (op : Nat) : Prop :=
  ∀ {w e sig b j i n ip l}, PhysicalEntry LiveQueueVisits w e sig b j i →
    IssuedCall w e sig b j i n ip → (regRax (traceWith e sig b j).cpu).toNat = op →
    j < l → (traceWith e sig b l).cpu.CPL = 3 →
    ∃ t m, ∃ c : PlatformState, ∃ r, t < m ∧ m ≤ l ∧
      ProcessView.Files.Applied (traceWith e sig b) j t ∧
      Frame FsRun.TableBytes (traceWith e sig b t).cpu.external c.cpu.external ∧
      AnswerReady w e sig b (UserResources w) i r m c

end Kernel.Proofs.Direct.ChildBirth
