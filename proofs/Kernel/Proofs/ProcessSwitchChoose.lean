import Kernel.Proofs.ProcessSwitchReadyPick
import Kernel.Proofs.ProcessSwitchTrapSaved

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open SlotModel.Schedule (stateWord)
open Assembly.Slice (UserResources)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {u : Option (Fin 16)} {ret ip result : Addr} {j k l : Nat} {i : Fin 16}

theorem SavedIssue.chosen (s : SavedIssue w e sig b j i ip result 1 x)
    (p : ParkFacts w e sig b u ret false k x) (pick : ParkChoice i ret (view x))
    (lo : j ≤ k) (hi : k ≤ l) (cov : Kernel.Spec.Execution.CoveredPrefix e sig b l)
    (next : ProcessView.Next (Kernel.Spec.Execution.traceWith e sig b) i j l) :
    ∃ c, Returned w e sig b j i ip result l c ∧ Frames i x c ∧ FetchClear c := by
  have wait : Waiting w e sig b j i ip result 1 k x :=
    ⟨s,by rw [p.actual]; exact Frame.refl _⟩
  obtain ⟨c,out,fr,_,clear⟩ := wait.chosen p pick lo hi cov next
  exact ⟨c,out,fr,clear⟩

end Kernel.Proofs.Direct.ProcessSwitch
