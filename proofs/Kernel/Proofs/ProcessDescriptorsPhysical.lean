import Kernel.Proofs.ProcessDescriptorsVisit
import Kernel.Proofs.AssemblyMatchedTargets
import Kernel.Proofs.AssemblyExecLive
import Kernel.Proofs.VisitTxSendRow

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace Kernel.Proofs.Direct.ProcessDescriptors
open Kernel.Spec Kernel.Spec.Execution Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open NetRun.DenialVisit (MatchedFamily)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
  {i : Slot} {fd : Fin 32} {k j : Nat}

theorem bound (boot : Booted pin w e b) (cov : CoveredPrefix e sig b j)
    (user : User (traceWith e sig b) j i)
    (nz : Transport.endpoint i.val fd.val ≠ 0)
    (hist : ∀ t, t < j → Call pin (traceWith e sig b) i t →
      pid (traceWith e sig b) t i = pid (traceWith e sig b) j i →
      ¬ Rebinds (traceWith e sig b t) fd.val) :
    Bound (traceWith e sig b) i j fd := by
  have family : MatchedFamily :=
    ⟨SlotModel.ProcessRun.Family.execLive,SlotModel.NetRow.VisitTx.txLive⟩
  have sim : Refinement.Match e sig b :=
    Refinement.Replays.matchRun (Refinement.GuardRule.replays family.guards) boot
  unfold User at user
  rw [sim.state cov] at user
  rcases (family.work.physical.user boot (sim.covered.mp cov) user.1).hit with
    ⟨_,v,src⟩ | ⟨priv,_,_⟩
  · have same : v = i := Option.some.inj (src.user.cpu.ready.slot.active.symm.trans user.2)
    subst v
    exact boundAtUser sim cov src.user nz hist
  exact absurd (priv.symm.trans user.1) (by decide)

theorem endpoint {p : Rings.Pipe} {write : Bool}
    (boot : Booted pin w e b) (first : FirstUser (traceWith e sig b) k)
    (cov : CoveredPrefix e sig b j) (call : Call pin (traceWith e sig b) i j)
    (sel : fd.val = (traceWith e sig b j).cpu.GPR[7].toNat)
    (idx : Transport.endpoint i.val fd.val = bootIndex p write + 1)
    (hist : ∀ t, k ≤ t → t < j → Call pin (traceWith e sig b) i t →
      ¬ Rebinds (traceWith e sig b t) fd.val) :
    Endpoint (traceWith e sig b) i j p write := by
  have nz : Transport.endpoint i.val fd.val ≠ 0 := by rw [idx]; exact Nat.succ_ne_zero _
  refine (bound boot cov ⟨call.1,call.2.1⟩ nz ?_).endpointAt sel idx
  intro t lt prev _
  exact hist t (Nat.le_of_not_lt fun early => first.2 t early prev.1) lt prev

end Kernel.Proofs.Direct.ProcessDescriptors
