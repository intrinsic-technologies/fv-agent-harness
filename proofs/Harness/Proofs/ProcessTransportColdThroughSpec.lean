import Harness.Proofs.HighMainBootPageSpec
import Harness.Proofs.ProcessTransportColdStores
import Harness.Proofs.ProcessTransportColdTraceSpec
import Harness.Proofs.ProcessScrubPhysicalSpec

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

open JobChannel.Startup (pcAt)
open _root_.Harness.Spec.Headline
open _root_.Harness.Proofs.ProcessScrub (AtCall Step)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def ColdBefore : Prop :=
  ∀ {r : KernelRun} {k : Nat} {s : Slot.CPU}, Slot.ProcessLaunch.ServiceGuest r k s →
    ∃ root, ColdMain r k s root ∧ BeforePage s root ∧ PageStores s root

def ServiceTrace.Earlier (r : KernelRun) (k i : Nat) : Prop :=
  ∀ a, k ≤ a → a < i → serviceArrival r a ServiceSite.pageConsumed ≠ true

def ServiceTrace.Arrived (r : KernelRun) (k l : Nat) : Prop :=
  ∃ a, k ≤ a ∧ a+1 = l ∧ serviceArrival r a ServiceSite.pageConsumed = true

def ServiceTrace.ColdThrough : Prop :=
  ∀ {r : KernelRun} {k t : Nat} {s root : Slot.CPU},
    Horizon r k t → ViewAt r k t → ExecutesForms r t →
    Slot.ProcessLaunch.ServiceGuest r k s → Boundary r k s →
    HighMain.TokenPlan r k s HighMain.PageSegment (HighMain.LaunchComplete r k root) →
    ServiceTrace.Through (Step r k t) (fun j => ¬ AtCall r j ∧ ServiceTrace.Earlier r k j) k t
      fun l => ∃ v, HighMain.LaunchComplete r k root v ∧ Boundary r l v ∧
        ServiceTrace.Arrived r k l

end JobChannel.HTTPS.Agent.ServiceElf.Transport
