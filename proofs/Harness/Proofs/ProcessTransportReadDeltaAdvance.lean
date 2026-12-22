import Harness.Proofs.ProcessTransportCursorCalls

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.PacketFilter
open Kernel.Spec.Machine (stackPtr stackTop)
open JobChannel.Controller (Edition)
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open X86Proofs (ReadyToStep)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def LibraryAdvance : Prop :=
  ∀ {r : KernelRun} {ed : Edition} {k i n t : Nat} {cfg : FilterConfig}
    {z : Socket} {s : Slot.CPU} {f : SecureForeign},
    PinnedRun r ed → Horizon r k t → ViewAt r k t → TlsLibraryContractAt r t →
    ExecutesForms r t → Linked r k n t cfg z s → InLibrary r k i (k+n) f →
    ¬ CallbackSite (stackTop (slotCpu r (i+1))) →
    (mbedBioCapable f → JobChannel.Startup.Mapped ServiceElf.image s) →
    WireFromTls r t ∨ ∃ m u, Linked r k m t cfg z u ∧ SameTransport s u ∧
      NoSend r (k+n) (k+m) ∧ LibraryChanges f s u (stackPtr (slotCpu r (i+1))).toNat ∧
      ((n < m ∧ InLibrary r k i (k+m) f) ∨
       (n < m ∧ ReadyToStep u ∧ mbedReturn (slotCpu r (i+1)) (slotCpu r (k+m)) ∧
         mbedResult f (slotCpu r (i+1)) (slotCpu r (k+m))) ∨
       (n ≤ m ∧ k+m < t ∧ InLibrary r k i (k+m) f ∧
         ∃ w, Boundary r (k+m+1) w ∧ (Http.Cpu.At w 0x1630 ∨ Http.Cpu.At w 0x1685)))

end JobChannel.HTTPS.Agent.ServiceElf.Transport
