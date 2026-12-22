import Harness.Proofs.HighMainSpec
import Harness.Proofs.HighMainGuestSpec
import Harness.Proofs.ServiceMainReject

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain

open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open AppWalk (Resting config)
open History.Machine (batchPtr)
open Http.Cpu
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def FailureArea : Prop :=
  ∀ {root origin o s : Slot.CPU} {ret : Nat},
    Code.Failure.Sending root origin o s ret → Slot.Area (Code.Port.failure.base s) 5

def FailureWrite : Prop :=
  ∀ {r : KernelRun} {k n t : Nat} {z : Socket} {root origin o s : Slot.CPU} {ret : Nat},
    Run r k t → Linked r k n t (config r k) z s →
    Code.Failure.Sending root origin o s ret →
    Next r k n t z fun u => Code.Failure.Caller root origin o u ret ∧ At u 0x4c68

structure WriteBuffer (root s : Slot.CPU) (key : Option Bytes) (loop : Main.Loop)
    (batch : Bytes) : Prop where
  output : Code.Output root s key loop
  ptr : gpr s 8 = batchPtr
  size : (dword s 9).toNat = batch.length
  data : Resident s.external batchPtr batch

structure WriteSetup : Prop where
  header : ∀ {root s : Slot.CPU} {key : Option Bytes} {loop : Main.Loop} {batch : Bytes},
    WriteBuffer root s key loop batch → At s 0x4b16 → batch.length ≤ 0x100000 →
    ∃ u, CertWalk s u ∧ Stable s u ∧ WriteBuffer root u key loop batch ∧
      At u Code.Port.replyHead.top ∧ Code.Port.replyHead.used u = 0 ∧
      Resident u.external (Code.Port.replyHead.base u) (_root_.JobChannel.Harness.Frame.reply batch).header
  body : ∀ {root s : Slot.CPU} {key : Option Bytes} {loop : Main.Loop} {batch : Bytes},
    WriteBuffer root s key loop batch → At s 0x4b69 →
    ∃ u, CertPath s u Code.Port.replyData.top ∧ WriteBuffer root u key loop batch ∧
      Code.Port.replyData.used u = 0

def ReplyWrite : Prop :=
  ∀ {r : KernelRun} {k n t : Nat} {z : Socket} {root s : Slot.CPU}
    {loop : Main.Loop} {batch : Bytes},
    Run r k t → Linked r k n t (config r k) z s → Resting r k z s →
    Code.Output root s (Main.bootKey r k) loop → At s 0x4b16 →
    gpr s 8 = batchPtr → (dword s 9).toNat = batch.length →
    batch.length ≤ 0x100000 → Resident s.external batchPtr batch → batch ≠ [] →
    Next r k n t z fun u => Resting r k z u ∧
      Code.Output root u (Main.bootKey r k) loop ∧ At u 0x4b9d

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
