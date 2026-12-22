import Kernel.Proofs.BlockedOriginRegularScan
import Kernel.Proofs.ProcessOutScheduleRelation
import Kernel.Proofs.RestartPreserves

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PipeRetry
open Kernel.Spec Kernel.Spec.Guarantees
open RunGuardCold ProcessSwitch
set_option autoImplicit false
set_option maxRecDepth 8192

theorem scheduleG {R : TraceStates → Nat → Nat → Prop}
    (rows : ProcessOutside.ScheduleProof.RowRelation R) (retry : CallbackG R)
    (restart : ProcessPipeVisit.RestartByUserPreserves R) : ScheduleG R := by
  refine scheduleWithFrames rows.refl rows.trans rows.scan rows.wake retry ?_
  intro w e sig b u ret k x v l facts choice run le inside cov user
  rcases restart facts choice run le inside cov user with
    ⟨d,y,kd,dl,wait,round,frames,rel⟩ | ⟨rel,frames⟩
  · have fresh := wait.parkFacts (fun _ h => nomatch h)
    exact .inr ⟨d,y,kd,Nat.le_of_lt dl,⟨none,0x2071d0,fresh,.inl (scanRound fresh round)⟩,
      rel,fun i blocked => frames i blocked.1⟩
  exact .inl ⟨rel,fun i blocked => frames i blocked.1⟩

end Kernel.Proofs.Direct.PipeRetry
