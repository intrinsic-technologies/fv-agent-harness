import Harness.Proofs.ProcessTransportAppHandshakeRoute
import Harness.Proofs.ProcessTransportActiveSetup
import Harness.Proofs.ProcessServiceCallsStages
import Harness.Proofs.ServiceHttpCleanup
import Harness.Proofs.ServiceStringPostHistory

set_option autoImplicit false
set_option maxRecDepth 8192
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppHandshake
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ProcessScrub (Regular AtCall)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def RegularWalk : Prop :=
  ∀ {r : KernelRun} {k i t : Nat} {z : Socket} {s root : Slot.CPU},
    ServiceTrace.Run r k t → k ≤ i → i ≤ t → Boundary r i s →
    Reach (AppWalk.config r k) z → Main.bootKey r k ≠ none →
    Secure.Setup.State s 0x1568 → z.q.pending = [] →
    (gpr s 0 = 0xffffffff ∨
      (gpr s 0 = 0 ∧ CloseWait s (AppWalk.config r k) z ∧ memLoad s.external Global.state 32 = 2)) →
    stackPtr s = 0x103fef930 →
    Upper s (stackPtr s + 24) (Secure.startBank root (pcAt 0x1af5)) →
    stackPtr s + 80 = Http.Cpu.stackBuf root → stackPtr root + 8 = Http.Cpu.stackBuf root →
    memLoad s.external Secure.verifiedAddr 8 ≠ 1 → ActiveSetup r k i → PostHistory r k i →
    ServiceTrace.Through (Regular r k t) (fun j => ¬ AtCall r j) i t fun l =>
      ∃ y v ok, Boundary r l v ∧ Reach (AppWalk.config r k) y ∧ Completed r k i l s v ok ∧
        ((gpr s 0 = 0xffffffff ∧ ok = false ∧ y = z ∧ v.external = s.external) ∨
         (gpr s 0 = 0 ∧ y.phase = .online ∧ ∃ peer, Recv.NetworkAt v (AppWalk.config r k) y peer)) ∧
        NoReset r k i l ∧ PostHistory r k l

def RegularReturn : Prop :=
  ∀ {r : KernelRun} {k i t : Nat} {z : Socket} {s root : Slot.CPU},
    ServiceTrace.Run r k t → k ≤ i → i ≤ t → Boundary r i s →
    Reach (AppWalk.config r k) z → Launch.Machine.Frame s 0x1604 0 [] →
    Upper s (stackPtr s + 24) (Secure.startBank root (pcAt 0x1af5)) →
    stackPtr s = 0x103fef930 →
    ServiceTrace.Through (Regular r k t) (fun j => ¬ AtCall r j) i t fun l =>
      ∃ v, Boundary r l v ∧ Reach (AppWalk.config r k) z ∧
        Http.Cpu.At v 0x1af5 ∧ Kept root v ∧ stackPtr v = stackPtr s + 80 ∧
        v.external = s.external ∧ gpr v 0 = (dword s 3).setWidth 64 ∧
        NoReset r k i l ∧ CleanLow r i l

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppHandshake
