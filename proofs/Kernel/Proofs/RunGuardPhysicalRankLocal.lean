import Kernel.Proofs.RunGuardPhysicalReturnLocal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (AtCut PhysicalPlan VisitInvariant Waiting Answer ServiceCut)
open Assembly.Slice (UserResources)
open SlotModel.Schedule (roundSlot)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 480000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x c z : PlatformState} {k l cost t total : Nat} {i v : Fin 16} {ret : Addr}

variable {start : Nat}

theorem ParkNext.serviceAway {y : PlatformState} {n : Nat}
    (post : ParkNext w e sig b x n l y)
    (blocked : ProcessRun.field y 0 ProcessRun.lm.procStateOff = 2)
    (user : y.cpu.CPL = 3) : ¬ Transport.active y 0 := by
  intro active
  rcases post with (⟨_,v,src⟩ | ⟨priv,_,_⟩) | ⟨_,_,_,_,_,_,entry,_⟩
  · obtain rfl := Option.some.inj (src.user.cpu.ready.slot.active.symm.trans active)
    exact absurd (src.user.runnable.symm.trans blocked) (by decide)
  · rw [priv] at user
    contradiction
  have priv : y.cpu.CPL = 0 := entry.facts.ready.core.priv
  exact absurd (priv.symm.trans user) (by decide)

end Kernel.Proofs.Direct.RunGuardCold
