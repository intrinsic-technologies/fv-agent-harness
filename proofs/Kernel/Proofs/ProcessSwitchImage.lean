import Kernel.Proofs.ProcessSwitchRows
import Kernel.Proofs.ProcessSwitchVisit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (IssuedCall)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false

def ImageCut (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (k l : Nat) : Prop :=
  let s := traceWith e sig b
  ∃ t, k < t ∧ t ≤ l ∧ Approach w e sig b t (s t) ∧
    Frame (IssueBytes i) (s k).cpu.external (s t).cpu.external ∧
    Frame (UserState.Reads i) (s k).cpu.external (s t).cpu.external ∧
    Frame (FxState.Save.region i) (s k).cpu.external (s t).cpu.external ∧
    SlotModel.Schedule.owner (s t).cpu.external ≠ SlotModel.SysTransition.slotWord (some i)

def ImageCuts : Prop :=
  ∀ {w e sig b i k v l}, KernelVisit w e sig b k v → i ≠ v → k < l →
    CoveredPrefix e sig b l → (traceWith e sig b l).cpu.CPL = 3 →
    (∀ t, k ≤ t → t ≤ l → Transport.live ProcessRun.lm (traceWith e sig b t) i) →
    ImageCut w e sig b i k l

def ImageCalls (accepts : Nat → Prop) : Prop :=
  ∀ {w e sig b j v n ip d i}, PhysicalEntry LiveQueueVisits w e sig b j v →
    IssuedCall w e sig b j v n ip → accepts (ProcessView.nr (traceWith e sig b) j) →
    i ≠ v → j < d → CoveredPrefix e sig b d → (traceWith e sig b d).cpu.CPL = 3 →
    (∀ t, j ≤ t → t ≤ d → Transport.live ProcessRun.lm (traceWith e sig b t) i) →
    ImageCut w e sig b i j d

end Kernel.Proofs.Direct.ProcessSwitch
