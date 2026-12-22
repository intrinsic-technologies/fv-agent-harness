import Harness.Proofs.HighMainWriteSpec
import Harness.Proofs.ProcessServiceCallsStages

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain

open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open _root_.Harness.Spec.Headline
open _root_.Harness.Proofs.Headline.Transport (Socket)
open AppWalk (Resting)
open History.Machine (batchPtr)
open Http.Cpu
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def FailureWriteTrace : Prop :=
  ∀ {r : KernelRun} {k t i : Nat} {root origin o s : Slot.CPU} {ret : Nat},
    ServiceTrace.Run r k t → ServiceTrace.Visit r k t i s →
    (∃ a, k ≤ a ∧ a < i ∧ serviceArrival r a ServiceSite.pageConsumed = true) →
    Code.Failure.Sending root origin o s ret →
    ServiceTrace.Stage r k t i fun l => ∃ u, ServiceTrace.Visit r k t l u ∧
      Code.Failure.Caller root origin o u ret ∧ At u 0x4c68

def ReplyWriteTrace : Prop :=
  ∀ {r : KernelRun} {k t i : Nat} {z : Socket} {root s : Slot.CPU}
    {loop : Main.Loop} {batch : Bytes},
    ServiceTrace.Run r k t → ServiceTrace.Live r k t i s → Resting r k z s →
    Code.Output root s (Main.bootKey r k) loop → At s 0x4b16 →
    gpr s 8 = batchPtr → (dword s 9).toNat = batch.length →
    batch.length ≤ 0x100000 → Resident s.external batchPtr batch → batch ≠ [] →
    ServiceTrace.Stage r k t i fun l => ∃ u, ServiceTrace.Live r k t l u ∧ Resting r k z u ∧
      Code.Output root u (Main.bootKey r k) loop ∧ At u 0x4b9d

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
