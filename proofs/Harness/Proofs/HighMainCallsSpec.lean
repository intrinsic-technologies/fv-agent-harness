import Harness.Proofs.ProcessTransportColdScope
import Harness.Proofs.ProcessTransportColdStores
import Harness.Proofs.ProcessTransportPollClockCert
import Harness.Proofs.ServiceMainCalls
import Harness.Proofs.ServiceStepsWindow

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain

open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Http.Cpu
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

structure Calls : Prop where
  consumeCall : ∀ {s : Slot.CPU} {n : Nat}, Saved s 0x49a2 (n+1) [] →
    ∃ t, BeforePage s t ∧ PageStores s t ∧ Code.Invoke s t 0x18e5 0x49b8 n ∧
      gpr t 7 = Code.access ∧ gpr t 6 = 0x103ef0000 ∧ Keep s t [4,7,6]
  initialClockCall : ∀ {s : Slot.CPU}, Saved s 0x49b8 6 [] →
    ∃ x t a, CertPath s x 0x49bb ∧ Saved x 0x49bb 6 [] ∧
      gpr x = setReg (gpr s) 15 ((dword s 0).setWidth 64) ∧ CertClockCall x t a 0x49c0
  requestClockCall : ∀ {s : Slot.CPU}, Saved s 0x4a90 6 [] →
    ∃ t a, CertClockCall s t a 0x4a95
  checkCall : ∀ {s : Slot.CPU} {n : Nat}, Saved s 0x4ab5 (n+1) [] →
    ∃ t, CertWalk s t ∧ Code.Invoke s t 0x23aa 0x4ac0 n ∧
      gpr t 7 = gpr s 15 ∧ gpr t 6 = (dword s 12).setWidth 64 ∧ Keep s t [4,7,6]
  postCall : ∀ {s : Slot.CPU} {n : Nat}, Saved s 0x4ad1 (n+1) [] →
    ∃ t, CertWalk s t ∧ Code.Invoke s t 0x1a82 0x4aed n ∧
      gpr t 7 = Code.access ∧ gpr t 6 = gpr s 0 ∧ gpr t 2 = (dword s 12).setWidth 64 ∧
      gpr t 3 = 0x100fe7db0 ∧ gpr t 1 = 0x100fe7db0 ∧ Keep s t [4,7,6,2,3,1]
  deliverCall : ∀ {s : Slot.CPU} {n : Nat}, Saved s 0x4af5 (n+1) [] →
    ∃ t, CertWalk s t ∧ Code.Invoke s t 0x2bc7 0x4aff n ∧
      gpr t 7 = gpr s 3 ∧ gpr t 6 = (dword s 0).setWidth 64 ∧ Keep s t [4,7,6]
  finishedCall : ∀ {s : Slot.CPU} {n : Nat}, Saved s 0x4b9d (n+1) [] →
    ∃ t, CertWalk s t ∧ Code.Invoke s t 0x2f48 0x4ba2 n ∧ Keep s t [4]
  rejectCall : ∀ {s : Slot.CPU} {n : Nat}, Saved s 0x4bf6 (n+1) [] →
    ∃ t, CertWalk s t ∧ Code.Invoke s t 0x4c0f 0x4bfb n ∧ Keep s t [4]
  invalidCall : ∀ {s : Slot.CPU} {n : Nat}, Saved s 0x4bfd (n+1) [] →
    ∃ t, CertWalk s t ∧ Code.Invoke s t 0x4c0f 0x4c02 n ∧ Keep s t [4]

def RejectStep : Prop :=
  ∀ {s : Slot.CPU} {n : Nat}, Saved s 0x4bf6 (n+1) [] →
    ∃ t, CertStep s t ∧ Code.Invoke s t 0x4c0f 0x4bfb n ∧ Keep s t [4]

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
