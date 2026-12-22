import Harness.Proofs.AppWalkStart
import Harness.Proofs.ProcessServiceCallsStages
import Harness.Proofs.ProcessTransportActiveSetup
import Harness.Proofs.ProcessTransportAppEntryArena
import Harness.Proofs.ServiceStringPostHistory

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppWalk
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ProcessScrub (Regular AtCall)
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer JobChannel.Network.Fixture
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def TraceConnection (r : KernelRun) (k : Nat) (z : Socket) (s : Slot.CPU) (ok : Bool) : Prop :=
  (ok = false ∧ memLoad s.external Secure.connectedAddr 8 = 0 ∧
    (memLoad s.external Secure.startedAddr 8 = 1 ∨ Secure.ZeroArena s.external)) ∨
  (memLoad s.external Secure.connectedAddr 8 = 1 ∧ memLoad s.external Secure.startedAddr 8 = 1 ∧
    z.phase = .online ∧ ∃ peer, Recv.NetworkAt s (config r k) z peer)

structure TraceStarted (r : KernelRun) (k : Nat) (z : Socket) (s u : Slot.CPU)
    (ok : Bool) : Prop where
  here : Http.Cpu.At u 0x1af5
  sp : stackPtr u = stackPtr s + 8
  kept : Kept s u
  delta : Secure.StartDelta s u (stackPtr s).toNat
  answer : gpr u 0 = if ok then 1 else 0
  verified : memLoad u.external Secure.verifiedAddr 8 = if ok then 1 else 0
  connection : TraceConnection r k z u ok

def TraceStart : Prop :=
  ∀ {r : KernelRun} {k i t : Nat} {z : Socket} {s : Slot.CPU},
    ServiceTrace.Run r k t → k ≤ i → i ≤ t → Boundary r i s →
    Reach (config r k) z → Main.bootKey r k ≠ none → SocketAt s z → z.phase = .idle →
    Secure.Scrubbed s.external → Resident s.external Secure.accessAddr (mac (config r k).nicMac) →
    Secure.Point s 0x1325 17 [pcAt 0x1af5] → gpr s 7 = Secure.accessAddr →
    Secure.StartAccess s → WritableRange s (stackPtr s - 72) 6 →
    Secure.globalEnd + 408 ≤ (stackPtr s).toNat → stackPtr s = 0x103fef978 →
    stackPtr s + 8 = Http.Cpu.stackBuf s →
    ServiceTrace.Through (Regular r k t) (fun j => ¬ AtCall r j) i t fun l =>
      ∃ y u ok, Boundary r l u ∧ Reach (config r k) y ∧ TraceStarted r k y s u ok ∧
        (memLoad u.external Secure.connectedAddr 8 = 1 → ActiveSetup r k l) ∧
        (memLoad u.external Secure.startedAddr 8 = 1 → ArenaBefore r k l) ∧
        (memLoad u.external Secure.startedAddr 8 = 1 → PostHistory r k l)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppWalk
