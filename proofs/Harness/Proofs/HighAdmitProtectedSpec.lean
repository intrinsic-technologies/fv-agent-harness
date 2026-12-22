import Harness.Proofs.HighAdmitSpec
import Harness.Proofs.ProcessScrubWalk

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open History.Machine

def ProtectedAdmitWalk : Prop :=
  ∀ {s : Slot.CPU} {state : History.State} {bs : Bytes},
    Binary.Site Admission.code s 0x23aa → Entry .send s state bs →
    stackTop s = pcAt 0x4ac0 →
    ∃ t, Body .send s t (History.check state bs) ∧ ProtectedWalk s t

theorem ProtectedAdmitWalk.admitWalk (h : ProtectedAdmitWalk) : AdmitWalk := by
  intro s state bs site entry ret
  obtain ⟨t,body,path⟩ := h site entry ret
  exact ⟨t,body,path.walk⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
