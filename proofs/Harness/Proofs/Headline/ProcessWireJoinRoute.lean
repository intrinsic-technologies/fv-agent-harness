import Harness.Proofs.ProcessSlotServiceCursor
import Harness.Proofs.ProcessTransportCursorForms
import Harness.Proofs.ProcessTransportCursorNetwork

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open JobChannel.Controller (Edition)
open Slot.ProcessLaunch (ServiceGuest)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def NextSegment (r : KernelRun) (k t : Nat) (cfg : FilterConfig)
    (P : Nat → Socket → Slot.CPU → Prop) (n : Nat) : Prop :=
  WireFromTls r t ∨ ∃ m y u, n < m ∧ Linked r k m t cfg y u ∧ P m y u

def Segments (r : KernelRun) (k t : Nat) (cfg : FilterConfig)
    (P : Nat → Socket → Slot.CPU → Prop) : Prop :=
  ∀ {n z s}, k+n < t → Linked r k n t cfg z s → P n z s → NextSegment r k t cfg P n

def ServiceRoute : Prop :=
  ∀ {r : KernelRun} {ed : Edition} {k t : Nat} {s : Slot.CPU},
    PinnedRun r ed → Horizon r k t → FirstUser r.state k → ViewAt r k t →
    TlsLibraryContractAt r t → ExecutesForms r t → Dispatches r k t → SendReturns r t →
    ServiceGuest r k s → GlobalAccess s → SocketAt s {} →
    ∃ (cfg : FilterConfig) (P : Nat → Socket → Slot.CPU → Prop), P 0 {} s ∧ Segments r k t cfg P

end JobChannel.HTTPS.Agent.ServiceElf.Transport
