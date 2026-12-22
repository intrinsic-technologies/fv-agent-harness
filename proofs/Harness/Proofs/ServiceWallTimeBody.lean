import Harness.Proofs.ProcessTransportCursorClock
import Harness.Proofs.ProcessTransportCursorPreserve
import Harness.Proofs.ServiceSecureWall
import Harness.Proofs.ServiceObservableLibEffects

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline (WireFromTls mbedCode)
open _root_.Harness.Proofs.Headline.Transport (Socket)
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

structure WallTimeCall (s : Slot.CPU) (top : Nat) : Prop where
  point : Secure.Point s 0xf8e 7 [stackTop s]
  caller : mbedCode (stackTop s) ∨ stackTop s = pcAt 0x1362
  upper : (stackPtr s).toNat ≤ top
  out : Secure.Wall.OptionalOut s (gpr s 7)
  dest : gpr s 7 ≠ 0 →
    Secure.Library.PrivateRange (gpr s 7).toNat ((gpr s 7).toNat + 8) ∧
    (gpr s 7).toNat + 8 ≤ top

def WallTimeBody : Prop :=
  ∀ {r : KernelRun} {k n t top : Nat} {cfg : FilterConfig} {z : Socket} {s : Slot.CPU},
    Linked r k n t cfg z s → Horizon r k t → ViewAt r k t → Dispatches r k t →
    Simulates r k t → WallTimeCall s top →
    WireFromTls r t ∨ ∃ m u value, n < m ∧ Linked r k m t cfg z u ∧
      NoSend r (k+n) (k+m) ∧ Secure.Wall.Result (physicalEnv r k t) s u value ∧
      SameTransport s u ∧ Secure.Delta s u top ∧ Secure.SameFlags s u ∧
      (mbedCode (stackTop s) → mbedCode u.RIP)

end JobChannel.HTTPS.Agent.ServiceElf.Transport
