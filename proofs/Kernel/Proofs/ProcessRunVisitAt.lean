import Kernel.Proofs.AssemblyVisitPrefix
import Kernel.Proofs.AssemblyVisitUses

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open SlotModel.SysTransition.Driver.Framed (Prefix)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j n start : Nat} {V : Resume.Post} {T : Check}

theorem ordinaryCallPlanAt {y : PlatformState}
    (cut : AtCut VisitInvariant w e sig b start j y)
    (seen : ∃ t ≤ j, (traceWith e sig b t).cpu.CPL = 3)
    (origin : ServiceOrigin w e sig b j y)
    (db : DebugProtection w e sig b)
    (path : Resume.PlanCost e sig T n j y V)
    (proj : ∀ {k a c o}, T k a c o → OrdinaryCall w e sig k a c o) :
    Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) n j y V := by
  have hb := cut.boot
  have atJ := cut.actual
  subst atJ
  refine origin.guardPlan hb cut.covered cut.balance (cut.extra seen).calibrated cut.held path
    ?_ ?_
  · intro k a c o _ hit
    rcases proj hit with pre | leaf
    · have p := Prefix.passive (b := b) hb.1 pre
      exact ⟨p.2.1,p.1⟩
    exact RowLeaf.checked hb.1 leaf
  intro k _ _ edge hit
  rcases proj hit with pre | leaf
  · exact (prefixVisitEffects hb db edge pre).update
  exact (RowLeaf.visitEffects hb edge leaf).update

end Kernel.Proofs.Direct.NetRun.DenialVisit
