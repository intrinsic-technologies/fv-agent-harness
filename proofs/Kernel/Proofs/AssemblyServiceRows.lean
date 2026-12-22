import Kernel.Proofs.AssemblyPlanTarget
import Kernel.Proofs.AssemblyServiceCut

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {k : Nat} {i : Fin 16} {V : Resume.Post}

theorem PhysicalEntry.backedVisit (h : PhysicalEntry ServiceVisits w e sig b k i) :
    PhysicalEntry (WithBacking VisitInvariant) w e sig b k i :=
  ⟨h.start,h.src,h.tr,h.log,h.here,h.before,h.balance,h.calibrated,h.pid,
    ⟨h.prior.1,h.prior.2.1⟩,⟨h.current.1,h.current.2.1⟩⟩

theorem PhysicalEntry.serviceCut (h : PhysicalEntry ServiceVisits w e sig b k i) :
    ServiceCut (traceWith e sig b) (k+1) :=
  h.current.2.2 (.inr ⟨k,rfl,h.src.user.cpu.ready.slot.user.cpl⟩)

theorem PhysicalPlan.service (h : PhysicalPlan VisitInvariant w e sig b V k x)
    (act : traceWith e sig b k = x) (cov : CoveredPrefix e sig b k)
    (finish : ∀ {l y}, V l y → y.cpu.CPL = 3 → ServiceCut (traceWith e sig b) l) :
    PhysicalPlan ServiceVisits w e sig b V k x := by
  obtain ⟨n,pos,path⟩ := h.withBacking
  let T : Check := fun j a c o =>
    PhysicalTick (WithBacking VisitInvariant) w e sig b j a c o ∧ traceWith e sig b j = a
  have logged := path.onTrace (H := fun _ _ => True) (Q := T) act cov trivial
    (fun _ step atK _ _ => ⟨⟨step,atK⟩,trivial⟩)
  refine ⟨n,pos,(logged.mapTarget (Q := PhysicalTick ServiceVisits w e sig b) ?_).weaken
    (fun out => out.1)⟩
  rintro j a c o _ ⟨tick,actual⟩ target
  refine ⟨tick.priv,tick.transport,tick.clock,tick.pid,?_⟩
  rintro ⟨held,old,_⟩
  have next := tick.carry ⟨held,old⟩
  refine ⟨next.1,next.2,?_⟩
  rintro (user | ⟨t,eq,user⟩)
  · rcases target with done | ⟨_,_,more,_⟩
    · exact finish done.1 user
    · rw [more.priv] at user
      contradiction
  · have same := Nat.succ.inj eq
    subst t
    rw [actual,tick.priv] at user
    contradiction

end Kernel.Proofs.Direct.NetRun.DenialVisit
