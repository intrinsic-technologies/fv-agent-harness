import Kernel.Proofs.RunGuardPhysicalReclaimEndpoint
import Kernel.Proofs.ScheduleRunParkInstallEndpoint

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (AtCut PhysicalPlan VisitInvariant Waiting Answer)
open Assembly.Slice (UserResources)
open SlotModel.Schedule (roundSlot)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 480000
set_option pp.structureInstances false

def RankedVisitPlan (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (V : Resume.Post) (k : Nat) (x : PlatformState) : Prop :=
  ∃ n, 0 < n ∧ Resume.PlanCost e sig (RankedKnown w e sig) n k x V

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x c z : PlatformState} {k l cost t total : Nat} {i v : Fin 16} {ret : Addr}

theorem RankedKnown.scan {y : PlatformState} {o : StepObs}
    (s : ScanLog.KernelTick ScanLog.kept w e sig k x y o) :
    RankedKnown w e sig k x y o :=
  .kernel (.scan s) (.ofRoles (s.frame.mono fun _ hp => .inl (.inl hp))) s.kernel.priv.2

theorem rankedVisitAfter {P V : Resume.Post}
    (first : Resume.PlanCost e sig (RankedKnown w e sig) cost k x P)
    (pos : 0 < cost) (next : ∀ {j y}, P j y → RankedVisitPlan w e sig V j y) :
    RankedVisitPlan w e sig V k x := by
  suffices ∃ d, Resume.PlanCost e sig (RankedKnown w e sig) (cost+d) k x V by
    obtain ⟨d,path⟩ := this
    exact ⟨cost+d,by omega,path⟩
  apply Cost.bindVariable first
  intro j y out
  obtain ⟨d,_,path⟩ := next out
  exact ⟨d,path⟩

variable {start : Nat}

end Kernel.Proofs.Direct.RunGuardCold
