import Harness.Spec.Service.Observable
import Harness.Proofs.ServiceStepsBoot
import Harness.Proofs.ServiceStepsSlot
import Harness.Proofs.ServiceStepsPhysical
import Harness.Proofs.ServiceStepsIssue
import Harness.Proofs.ServiceHistoryAdmission
import Harness.Spec.Service.Main
import Harness.Proofs.ServiceStepsFlow
import Harness.Proofs.ServiceHistoryMatch
import Harness.Proofs.ServiceHistoryReply
import Harness.Spec.Service.MainHeader
import Harness.Proofs.PipeCallEvents
import Harness.Proofs.ServiceKeyFailure
import Harness.Proofs.ServiceKeyReadAccess
import Harness.Proofs.ServiceDecodeQuote
import Harness.Proofs.ServiceHistoryDeliveryCall

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ServiceObservable

open Harness.Spec.Headline Harness.Spec.ServiceSlot Harness.Spec.ServiceSecurity
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open Kernel.Spec.Machine Kernel.Spec.Guarantees
open JobChannel (Bytes)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

attribute [local irreducible] Harness.Spec.Runtime.Run.state

variable {s t : SlotCPU} {key : Option Bytes} {r : KernelRun} {k i j : Nat}

theorem key_move (live : KeyLive s key) (safe : Code.PreservesPrivate s t) :
    KeyLive t key := by
  have before : Code.KeyLive s key := ⟨live.page,live.rejected,live.active⟩
  have after := before.move safe
  exact ⟨after.page,after.rejected,after.active⟩

theorem key_interval (live : KeyLive (slotCpu r i) key) (le : i ≤ j)
    (safe : ∀ u, i ≤ u → u < j → Code.PreservesPrivate (slotCpu r u) (slotCpu r (u+1))) :
    KeyLive (slotCpu r j) key := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction d with
  | zero => exact live
  | succ d ih =>
    exact key_move (ih fun u lo hi => safe u lo (Nat.lt_succ_of_lt hi))
      (safe (i+d) (Nat.le_add_right _ _) (Nat.lt_succ_self _))

end Harness.Proofs.ServiceObservable
