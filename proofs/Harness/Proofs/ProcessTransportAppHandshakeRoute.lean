import Harness.Proofs.ProcessTransportConnectWait
import Harness.Proofs.ProcessTransportCursorForms
import Harness.Proofs.ProcessTransportCursorNetwork
import Harness.Proofs.ProcessTransportQueueProof
import Harness.Proofs.ServiceSecureOpening

set_option autoImplicit false
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppHandshake
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

structure Completed (r : KernelRun) (k n m : Nat) (s v : Slot.CPU) (ok : Bool) : Prop where
  point : Secure.Point v 0x1604 8 []
  sp : stackPtr v = stackPtr s
  delta : Secure.Delta s v ((stackPtr s).toNat+24)
  answer : gpr v 3 = if ok then 1 else 0
  verified : memLoad v.external Secure.verifiedAddr 8 =
    if ok then 1 else memLoad s.external Secure.verifiedAddr 8
  started : memLoad v.external Secure.startedAddr 8 = memLoad s.external Secure.startedAddr 8
  connected : ok = true → memLoad v.external Secure.connectedAddr 8 = 1
  marked : gpr s 0 = 0 → memLoad v.external Secure.connectedAddr 8 = 1

def Walk : Prop :=
  ∀ {r : KernelRun} {ed : JobChannel.Controller.Edition} {k n t : Nat}
      {cfg : FilterConfig} {z : Socket} {s : Slot.CPU},
    PinnedRun r ed → Horizon r k t → ViewAt r k t → TlsLibraryContractAt r t →
    Main.bootKey r k ≠ none → ExecutesForms r t → Dispatches r k t → SendReturns r t →
    Linked r k n t cfg z s → Secure.Setup.State s 0x1568 → z.q.pending = [] →
    (gpr s 0 = 0xffffffff ∨
      (gpr s 0 = 0 ∧ CloseWait s cfg z ∧ memLoad s.external Global.state 32 = 2)) →
    WireFromTls r t ∨ ∃ m y v ok, n < m ∧ Linked r k m t cfg y v ∧ Completed r k n m s v ok ∧
      ((gpr s 0 = 0xffffffff ∧ ok = false ∧ y = z ∧ v.external = s.external) ∨
       (gpr s 0 = 0 ∧ (∃ peer, Session r k m t cfg y peer v) ∧ QueueProof.Eligible r k m y v ∧
         (ok = true → QueueProof.Clear y v)))

def Return : Prop :=
  ∀ {r : KernelRun} {k n t : Nat} {cfg : FilterConfig} {z : Socket} {s root : Slot.CPU},
    Horizon r k t → ViewAt r k t → ExecutesForms r t → Linked r k n t cfg z s →
    Launch.Machine.Frame s 0x1604 0 [] → Binary.floor ≤ (stackPtr s + 24).toNat →
    Upper s (stackPtr s + 24) (Secure.startBank root (pcAt 0x1af5)) →
    WireFromTls r t ∨ ∃ m v, n < m ∧ Linked r k m t cfg z v ∧
      Http.Cpu.At v 0x1af5 ∧ Kept root v ∧ stackPtr v = stackPtr s + 80 ∧
      v.external = s.external ∧ gpr v 0 = (dword s 3).setWidth 64 ∧
      QueueProof.Unsent r (k+n) (k+m)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppHandshake
