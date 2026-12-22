import Kernel.Proofs.PrepQuietReadSecureAnswer
import Kernel.Proofs.SysTransitionDelivery
import Kernel.Proofs.FsRunRecords

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Transport
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000

open Kernel.Spec.World Kernel.Spec.Layout Kernel.Spec.Statement Kernel.Proofs.Checked.Execution
namespace Secure

open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition
  (AtDispatchEntry Origin number)
open Kernel.Proofs.Direct.FsRun (TableBytes RuntimeTables SameChannels)
open Kernel.Proofs.Direct.Schedule (procTF procTF_nat OutsideTF)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {i : Fin 16} {k j : Nat} {ip : Addr} {a b c : PlatformState}
  {x y z : View} {s : TraceStates} {q : Addr}

theorem table_outside (i : Fin 16) (h : TableBytes q) : SysTransition.OutsideCall i q := by
  have lim := h.records.2
  unfold SysTransition.OutsideCall OutsideTF Window
  rw [procTF_nat]
  refine ⟨?_,by omega,by omega⟩
  rcases h with (h|h) | ⟨u,h⟩ | ⟨j,h⟩ | ⟨p,h⟩
  · unfold Window at h; omega
  · omega
  · unfold Window at h
    by_cases eq : u.val = i.val <;> omega
  · unfold Window at h; omega
  · unfold Window at h; omega

end Secure
end Kernel.Proofs.Direct.SlotModel.SysRead
