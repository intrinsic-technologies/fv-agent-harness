import Harness.Proofs.Guarantees.TlsJournalTraceSpec
import Harness.Proofs.ProcessTransportCursorSample

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.SegmentTLS
open _root_.Harness.Proofs.KernelSupport.LifterPaging (mapped_read)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3
attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

theorem backed {r : KernelRun} {j k t : Nat} {s : Slot.CPU}
    (b : Boundary r j s) (run : ServiceTrace.Run r k t) (lo : k ≤ j) (hi : j ≤ t) :
    Slot.Backed s.external.ram := by
  intro x valid
  have addr : (JobChannel.Startup.Window.view Slot.home Slot.pages).vaToPa x =
      some (Slot.phys x) := JobChannel.Startup.Window.translates.mpr ⟨valid,rfl⟩
  have same := (mapped_read s.external addr).symm.trans
    ((b.bytes x).symm.trans (mapped_read (Slot.cpu r j).external addr))
  exact (congrArg Option.isSome same).trans (sampleBacked run.view lo hi b.user x valid)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.SegmentTLS
