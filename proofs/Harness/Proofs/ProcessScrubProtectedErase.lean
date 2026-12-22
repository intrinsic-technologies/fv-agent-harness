import Harness.Proofs.HighMainRejectEraseSpec
import Harness.Proofs.LibTablesGeneric

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ProcessScrub
open Harness.Spec.ServiceSlot (Word)
open JobChannel.CoreTransfer (bump)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

theorem protectedErase [zone : SiteScope] {s u : Slot.CPU} {x : Word} {n : Nat}
    (walk : HighMain.EraseWalk x n s u) (safe : Code.apart x n)
    (high : 0x100160390 ≤ x.toNat) : ProtectedWalk s u := by
  induction walk with
  | nil => exact .nil _
  | cons step writes target _ ih =>
    refine .cons step ?_ target ih
    rcases writes with keep | ⟨i,lt,put⟩
    · exact keep
    · refine ⟨?_,.above put.change ?_⟩
      · intro y secret
        apply put.change.other
        have ne : y.toNat ≠ (bump x i).toNat := by
          intro eq
          exact safe.byte lt (eq ▸ secret)
        omega
      · have limit := safe.1
        rw [bump,BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega

end Harness.Proofs.ProcessScrub
