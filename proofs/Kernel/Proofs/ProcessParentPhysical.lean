import Kernel.Proofs.ProcessBoundary

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessParent
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Statement
open Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open ProcessRun (field lm)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {t j l : Nat} {i q : Fin 16}

theorem continuous (boot : Booted pin w e b) (cov : CoveredPrefix e sig b l)
    (seen : ∃ f ≤ t, (traceWith e sig b f).cpu.CPL = 3)
    (lo : t ≤ j) (hi : j < l) (user : ProcessView.User (traceWith e sig b) l i)
    (link : field (traceWith e sig b t) q 696 = field (traceWith e sig b t) i lm.procPidOff)
    (stay : ∀ d, t ≤ d → d ≤ l →
      Transport.live lm (traceWith e sig b d) i ∧ Transport.live lm (traceWith e sig b d) q ∧
      field (traceWith e sig b d) i lm.procPidOff = field (traceWith e sig b t) i lm.procPidOff ∧
      field (traceWith e sig b d) q lm.procPidOff = field (traceWith e sig b t) q lm.procPidOff) :
    field (traceWith e sig b j) q 696 = field (traceWith e sig b j) i lm.procPidOff := by
  have physical := ProcessBoundary.family.work.physical
  have land := physical.user boot cov user.1
  refine land.pid.parents.continuous seen lo (Nat.le_of_lt hi) user.1 ?_ link ?_
  · intro d td dl
    obtain ⟨f,ft,cpl⟩ := seen
    have cut := physical.cut boot (cov.mono (Nat.le_of_lt dl)) ⟨f,Nat.le_trans ft td,cpl⟩
    exact cut.2.1.1.1.family.unique
  · intro d td dl
    obtain ⟨p,c,pid,_⟩ := stay d td dl
    exact ⟨p,c,pid⟩

end Kernel.Proofs.Direct.ProcessParent
