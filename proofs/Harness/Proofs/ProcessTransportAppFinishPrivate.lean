import Harness.Proofs.ProcessTransportAppFinishPath
import Harness.Proofs.ProcessScrubWalk
import Harness.Proofs.LibTablesGeneric
import Harness.Proofs.ProcessTlsEntrySpEdges

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppFinish
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n m t : Nat} {cfg : FilterConfig} {z : Socket}
    {s u v : Slot.CPU} {vs : List Word}

open Launch.Machine (srcAddr srcEnd dstAddr dstEnd)

theorem Write.protect (w : Write s u) : ProtectedWrite s u := by
  cases w with
  | same mem => exact ⟨fun _ _ => by rw [mem],.still mem⟩
  | stack ch high =>
    refine ⟨?_,.stack ch high⟩
    intro x sensitive
    apply ch.other
    left
    apply Nat.lt_of_lt_of_le _ high
    rcases sensitive with ha | hb
    · exact Nat.lt_of_lt_of_le ha.2 (by decide : dstEnd ≤ globalEnd)
    · exact Nat.lt_of_lt_of_le hb.2 (by decide : srcEnd ≤ globalEnd)
  | @flag a ch which =>
    constructor
    · have dst : a.toNat+1 ≤ dstAddr.toNat ∨ dstEnd ≤ a.toNat := by
        rcases which with rfl | rfl | rfl <;> decide
      have src : a.toNat+1 ≤ srcAddr.toNat := by
        rcases which with rfl | rfl | rfl <;> decide
      intro x sensitive
      apply ch.other
      rcases sensitive with ha | hb
      · rcases dst with lt | ge
        · exact .inr (Nat.le_trans lt ha.1)
        · exact .inl (Nat.lt_of_lt_of_le ha.2 ge)
      · exact .inr (Nat.le_trans src hb.1)
    · apply LibFoot.GuestStore.outside ch
      rcases which with rfl | rfl | rfl <;> decide

theorem Ordinary.target (h : Ordinary u.RIP) : ProtectedTarget u :=
  ⟨h.1,h.2.1,fun eq => (h.2.2.1 eq).elim⟩

theorem Ordinary.observe (h : Ordinary u.RIP) (b : Boundary r (n+1) u) :
    TlsEntrySp.Observation r n :=
  TlsEntrySp.Observation.low b h.2.2.2

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppFinish
