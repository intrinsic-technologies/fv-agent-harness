import Harness.Proofs.HighMainWriteSpec
import Harness.Proofs.Guarantees.AuthorizeQuiet

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain

open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open _root_.Harness.Spec.Headline
open _root_.Harness.Spec.ServiceSlot (CodePort)
open _root_.Harness.Proofs.ServiceObservable (JournalQuiet)
open _root_.Harness.Spec.Runtime (large)
open Kernel.Spec.Guarantees.ProcessView (Call nr)
open Http.Cpu
open History.Machine (batchPtr)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def WritePrefix (r : KernelRun) (k n m : Nat) (xs : Bytes) : Prop :=
  ∃ out, Pipes.sent r k m .reply = Pipes.sent r k n .reply ++ out ∧ out <+: xs

def FailureWriteJournal : Prop :=
  ∀ {r : KernelRun} {k n t : Nat} {root origin o s : Slot.CPU} {ret : Nat},
    Run r k t → k+n ≤ t → Boundary r (k+n) s →
    Code.Failure.Sending root origin o s ret → Code.Port.failure.used s = 0 →
    (JournalQuiet r (k+n) t ∧ WritePrefix r k n (t-k) Code.Failure.bytes) ∨
      ∃ m u, n < m ∧ k+m ≤ t ∧ Boundary r (k+m) u ∧
        Code.Failure.Caller root origin o u ret ∧ At u 0x4c68 ∧
        JournalQuiet r (k+n) (k+m) ∧ WritePrefix r k n m Code.Failure.bytes

def HeaderArrival (r : KernelRun) (k n stop : Nat) : Prop :=
  ∃ e, k+n ≤ e ∧ e < stop ∧ serviceArrival r e CodePort.replyHead.site = true ∧
    Pipes.sent r k (e+1-k) .reply = Pipes.sent r k n .reply

def WriteNoRead (r : KernelRun) (start stop : Nat) : Prop :=
  ∀ j, start ≤ j → j < stop → Call large r.state 0 j →
    nr r.state j ≠ 0 ∧ nr r.state j ≠ 2

def ReplyWriteJournal : Prop :=
  ∀ {r : KernelRun} {k n t : Nat} {root s : Slot.CPU} {loop : Main.Loop} {batch : Bytes},
    Run r k t → k+n ≤ t → Boundary r (k+n) s →
    Code.Output root s (Main.bootKey r k) loop → At s 0x4b16 →
    gpr s 8 = batchPtr → (dword s 9).toNat = batch.length →
    batch.length ≤ 0x100000 → Resident s.external batchPtr batch → batch ≠ [] →
    let frame := (_root_.JobChannel.Harness.Frame.reply batch).bytes
    (JournalQuiet r (k+n) t ∧ ∃ out, Pipes.sent r k (t-k) .reply = Pipes.sent r k n .reply ++ out ∧
      out <+: frame ∧ (out ≠ [] → HeaderArrival r k n t)) ∨
    ∃ m u, n < m ∧ k+m ≤ t ∧ Boundary r (k+m) u ∧ Stable s u ∧
      Code.Output root u (Main.bootKey r k) loop ∧ At u 0x4b9d ∧
      JournalQuiet r (k+n) (k+m) ∧ WriteNoRead r (k+n) (k+m) ∧
      Pipes.sent r k m .reply = Pipes.sent r k n .reply ++ frame ∧ HeaderArrival r k n (k+m)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
