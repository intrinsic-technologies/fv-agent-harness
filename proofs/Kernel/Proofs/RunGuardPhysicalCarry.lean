import Kernel.Proofs.RunGuardPhysicalLast

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (AtCut PhysicalTick PhysicalPlan guardedUpdatePlan)
open SlotModel.FaultDispatch.RolesCut (through span_le)
open Assembly.Slice (UserResources)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 440000
set_option pp.structureInstances false

variable {H : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a x : PlatformState} {start j k n : Nat} {i : Fin 16} {ret : Addr} {V : Resume.Post}

theorem rankedRoles (path : Span e sig (RankedTick w e sig) j a k x)
    (hw : valid w) (actual : traceWith e sig b j = a) (cv : CoveredPrefix e sig b j)
    (roles : ProcessRun.Roles (traceWith e sig b) j) :
    ProcessRun.Roles (traceWith e sig b) k := by
  refine through (span_le path) ?_ roles
  intro t lo hi current
  have fr := ((path.traced actual cv).2.2 t lo hi).frame hw
  exact ⟨fr.action.step current,fr.skip⟩

end Kernel.Proofs.Direct.RunGuardCold
