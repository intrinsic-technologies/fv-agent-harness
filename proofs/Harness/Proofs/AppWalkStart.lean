import Harness.Proofs.AppWalk
import Harness.Proofs.ProcessTransportQueueProof
import Harness.Proofs.ServiceSecureOpening

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppWalk
open Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer JobChannel.Network.Fixture
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def Connection (r : KernelRun) (k n t : Nat) (z : Socket) (s : Slot.CPU) (ok : Bool) : Prop :=
  (ok = false ∧ memLoad s.external Secure.connectedAddr 8 = 0 ∧
    (memLoad s.external Secure.startedAddr 8 = 1 ∨ Secure.ZeroArena s.external)) ∨
  (memLoad s.external Secure.connectedAddr 8 = 1 ∧ memLoad s.external Secure.startedAddr 8 = 1 ∧
    (∃ peer, Session r k n t (config r k) z peer s) ∧ QueueProof.Eligible r k n z s ∧
    (ok = true → QueueProof.Clear z s))

structure Started (r : KernelRun) (k n t : Nat) (z : Socket) (s u : Slot.CPU) (ok : Bool) : Prop where
  here : Http.Cpu.At u 0x1af5
  sp : stackPtr u = stackPtr s + 8
  kept : Kept s u
  delta : Secure.StartDelta s u (stackPtr s).toNat
  answer : gpr u 0 = if ok then 1 else 0
  verified : memLoad u.external Secure.verifiedAddr 8 = if ok then 1 else 0
  connection : Connection r k n t z u ok

def SecureStart : Prop :=
  ∀ {r : KernelRun} {ed : JobChannel.Controller.Edition} {k n t : Nat} {z : Socket} {s : Slot.CPU},
    PinnedRun r ed → Horizon r k t → ViewAt r k t → TlsLibraryContractAt r t →
    ExecutesForms r t → Dispatches r k t → SendReturns r t → Main.bootKey r k ≠ none →
    Linked r k n t (config r k) z s → SocketAt s z → z.phase = .idle →
    Secure.Scrubbed s.external → Resident s.external Secure.accessAddr (mac (config r k).nicMac) →
    Secure.Point s 0x1325 17 [pcAt 0x1af5] → gpr s 7 = Secure.accessAddr →
    Secure.StartAccess s → WritableRange s (stackPtr s - 72) 6 →
    Secure.globalEnd + 408 ≤ (stackPtr s).toNat →
    WireFromTls r t ∨ ∃ m y u ok, n < m ∧ Linked r k m t (config r k) y u ∧
      Started r k m t y s u ok

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppWalk
