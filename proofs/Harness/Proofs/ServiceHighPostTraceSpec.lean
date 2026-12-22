import Harness.Proofs.ProcessServiceCallsStages
import Harness.Proofs.ProcessTransportAppFinishRoute
import Harness.Proofs.ProcessTransportActiveSetup
import Harness.Proofs.ProcessTransportAppEntryArena
import Harness.Proofs.ServiceStringPostHistory
import Harness.Proofs.HighHttpSpec
import Harness.Proofs.ServiceSecureSend

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPost
open _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ProcessScrub (Regular AtCall)
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def TraceSend : Prop :=
  ∀ {r : KernelRun} {k t i ra : Nat} {z : Socket} {peer : Peer} {s : Slot.CPU} {xs : Bytes},
    ServiceTrace.Run r k t → k ≤ i → i ≤ t → Boundary r i s →
    Reach (AppWalk.config r k) z → Main.bootKey r k ≠ none →
    z.phase = .online → Recv.NetworkAt s (AppWalk.config r k) z peer →
    ra ∈ [0x1bbb,0x1bca] → Secure.Point s 0x16fd 13 [pcAt ra] →
    ByteSource s (gpr s 7) xs → (gpr s 6).toNat = xs.length →
    (gpr s 7).toNat + xs.length ≤ 2^64 →
    ((stackPtr s).toNat ≤ (gpr s 7).toNat ∨
      (0x10016067c ≤ (gpr s 7).toNat ∧ (gpr s 7).toNat + xs.length ≤ 0x1013e7db0)) →
    stackPtr s = 0x103fef978 → stackPtr s + 8 = Http.Cpu.stackBuf s →
    ActiveSetup r k i → PostHistory r k i →
    ServiceTrace.Through (Regular r k t) (fun j => ¬ AtCall r j) i t fun m =>
      ∃ y q u ok env, Boundary r m u ∧ Reach (AppWalk.config r k) y ∧ y.phase = .online ∧
        Recv.NetworkAt u (AppWalk.config r k) y q ∧ Secure.Sent env s u xs ok ∧
        ActiveSetup r k m ∧ PostHistory r k m

def TraceResponse : Prop :=
  ∀ {r : KernelRun} {k t i : Nat} {z : Socket} {peer : Peer} {s : Slot.CPU},
    ServiceTrace.Run r k t → k ≤ i → i ≤ t → Boundary r i s →
    Reach (AppWalk.config r k) z → Main.bootKey r k ≠ none →
    z.phase = .online → Recv.NetworkAt s (AppWalk.config r k) z peer →
    Http.Cpu.ResponseInput s (pcAt 0x1bd6) → stackPtr s = 0x103fef978 →
    ActiveSetup r k i → PostHistory r k i →
    ServiceTrace.Through (Regular r k t) (fun j => ¬ AtCall r j) i t fun m =>
      ∃ y q u raw, Boundary r m u ∧ Reach (AppWalk.config r k) y ∧ y.phase = .online ∧
        Recv.NetworkAt u (AppWalk.config r k) y q ∧ HighHttp.Result s u raw ∧
        ActiveSetup r k m ∧ PostHistory r k m

def TraceFinish : Prop :=
  ∀ {r : KernelRun} {k t i : Nat} {z : Socket} {s : Slot.CPU},
    ServiceTrace.Run r k t → k ≤ i → i ≤ t → Boundary r i s →
    Reach (AppWalk.config r k) z → Main.bootKey r k ≠ none →
    Secure.Point s 0x181f 9 [pcAt 0x1b97] →
    Secure.globalEnd + 344 ≤ (stackPtr s).toNat →
    (memLoad s.external Secure.verifiedAddr 8 = 1 →
      memLoad s.external Secure.connectedAddr 8 = 1) →
    (memLoad s.external Secure.connectedAddr 8 = 1 →
      z.phase = .online ∧ ∃ peer, Recv.NetworkAt s (AppWalk.config r k) z peer) →
    stackPtr s = 0x103fef978 →
    (memLoad s.external Secure.connectedAddr 8 = 1 → ActiveSetup r k i) →
    (memLoad s.external Secure.startedAddr 8 = 1 → ArenaBefore r k i) →
    (memLoad s.external Secure.startedAddr 8 = 1 → PostHistory r k i) →
    ServiceTrace.Through (Regular r k t) (fun j => ¬ AtCall r j) i t fun m =>
      ∃ y u, Boundary r m u ∧ Reach (AppWalk.config r k) y ∧ AppFinish.Done s u z y

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPost
