import Harness.Proofs.ProcessTransportCursorPrefix

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.QueueProof

open _root_.Harness.Spec.Headline
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

structure Unsent (r : KernelRun) (j l : Nat) : Prop where
  quiet : ∀ i, j ≤ i → i < l → serviceArrival r i ServiceSite.sendBlock = false

variable {r : KernelRun} {j l m : Nat}

theorem Unsent.ofNoSend (h : NoSend r j l) : Unsent r j l := ⟨h.quiet⟩

theorem Unsent.empty : Unsent r j j := ⟨fun _ lo hi => by omega⟩

theorem Unsent.join (h : Unsent r j l) (next : Unsent r l m) : Unsent r j m := by
  constructor
  intro i lo hi
  rcases Nat.lt_or_ge i l with early | late
  · exact h.quiet i lo early
  exact next.quiet i late hi

end JobChannel.HTTPS.Agent.ServiceElf.Transport.QueueProof
