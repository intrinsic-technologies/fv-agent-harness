import Kernel.Proofs.DwordCompareWriteUser
import Kernel.Proofs.RunNmiLocal
import Kernel.Proofs.AssemblyRun
import Kernel.Proofs.SlotModelTrapSelected

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Schedule (SwitchCheck SwitchReturn TrapSwitchCheck TrapSwitchReturn)
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtDispatchEntry IssuedCall)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (Step Scheduled pid)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {root : Option (Fin 16)}
  {a b c : PlatformState} {i j k l n : Nat} {ip sp ret : Addr} {u : Fin 16}
  {P : Check} {Z : Resume.Post} {online : Bool}

theorem Resources.trapSwitchSpan (h : Resources a.cpu.external) (hw : valid w)
    (path : Span e sig (TrapSwitchCheck w e sig root) i a l c) :
    Resources c.cpu.external := by
  apply path.fold (fun _ z => Resources z.cpu.external) h
  intro _ _ _ _ old edge step
  rcases step with checked | switched
  · refine old.keep (checked.outside.mono ?_)
      (fun q _ => SlotModel.HighCert.replayPresent edge checked.replays q)
    intro q hp
    refine ⟨Direct.Inputs.stable hw hp.records.input,?_⟩
    have := hp.bounds
    rintro (busy | ist)
    · have := busy.bounds
      omega
    unfold Trap.Ist at ist
    omega
  exact old.control switched.control

end Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
