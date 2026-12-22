import Harness.Proofs.ProcessServiceCallsCut
import Harness.Proofs.ProcessTransportCursorVisit

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Spec.Runtime (large)

variable {r : KernelRun} {k t i j : Nat}

theorem Horizon.noPriorExit (p : Horizon r k t) (view : ViewAt r k t)
    (ki : k ≤ i) (ij : i < j) (jt : j ≤ t) (user : User r.state j 0)
    (call : Call large r.state 0 i) : nr r.state i ≠ 25 := by
  intro exit
  have start : User r.state i 0 := ⟨call.1,call.2.1⟩
  have ended : Exit r.state 0 i (k+(t-k)) :=
    view.exit 0 i ki (by omega) call exit
  exact ended j ij (by omega) user
    ((servicePid p.kernel (p.cov.mono jt) user).trans
      (servicePid p.kernel (p.cov.mono (by omega)) start).symm)

theorem Horizon.callHistory (p : Horizon r k t) (view : ViewAt r k t)
    (jt : j ≤ t) (user : User r.state j 0)
    (calls : ∀ i, k ≤ i → i < j → Call large r.state 0 i →
      nr r.state i ∈ [0, 1, 25, 32, 33, 34, 35, 36]) : HighSys.History r k j := by
  intro i ki ij call
  have yes := calls i ki ij call
  have no := p.noPriorExit view ki ij jt user call
  simp only [List.mem_cons] at yes ⊢
  exact yes.imp_right fun rest => rest.imp_right fun last => last.resolve_left no

theorem serviceCallsOfCut (calls : ServiceCallsAtCut) : ServiceCalls := by
  intro r ed k t pin p first view tls forms dispatch sends j _ jt user
  apply p.callHistory view jt user
  intro i ki ij
  exact calls pin p first view tls forms dispatch sends i ki (Nat.lt_of_lt_of_le ij jt)

end JobChannel.HTTPS.Agent.ServiceElf.Transport
