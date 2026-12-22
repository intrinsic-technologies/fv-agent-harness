import Harness.Proofs.ProcessTransportCursorJournal

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open _root_.Harness.Proofs.ServiceObservable (JournalQuiet)
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter

abbrev JournalCut (r : KernelRun) (start t : Nat) : Prop :=
  JournalQuiet r start t ∧ PostCalls r start t

theorem JournalLinked.finishCut {start k n t : Nat} {r : KernelRun} {cfg : FilterConfig}
    {z : Socket} {s : Slot.CPU} (h : JournalLinked start r k n t cfg z s)
    (endAt : k+n = t) : JournalCut r start t := by
  rw [← endAt]
  exact ⟨h.quiet,h.calls⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
