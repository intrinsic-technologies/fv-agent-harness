import Harness.Proofs.ProcessTransportCursorCall
import Harness.Proofs.ProcessTransportCursorStart
import Harness.Proofs.ProcessServiceLaunch
import Harness.Proofs.ProcessCut

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.PacketFilter
open _root_.Harness.Proofs.ProcessSlotTransport (ExecClear WindowMapped Agree)
open _root_.Harness.Spec.Headline
open _root_.Harness.Spec.Runtime (large)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k t : Nat}

theorem Horizon.start (p : Horizon r k t) :
    WireFromTls r t ∨ (k < t ∧ FirstUser r.state k) := by
  have info := _root_.Harness.Proofs.ProcessCut.start r t
  rw [← p.first] at info
  have earlier : ∀ j < k, (r.state j).cpu.CPL ≠ 3 := by
    rcases info.2 with first | ⟨eq,none⟩
    · exact first.2
    · exact fun j lt => none j (by omega)
  rcases Nat.lt_or_eq_of_le info.1 with lt | eq
  · exact .inr ⟨lt,info.2.resolve_right (fun h => Nat.ne_of_lt lt h.1)⟩
  · have cut := AtCut.initial p.frames info.1 earlier r.world.netCfg
    exact .inl (cut.finish p.kernel p.cov p.first info.1 (fun _ lo hi => by omega))

end JobChannel.HTTPS.Agent.ServiceElf.Transport
