import Kernel.Proofs.ProcessRunOwner
import Kernel.Proofs.AssemblySliceCostInvalid
import Kernel.Proofs.RegistryPCJournalPlan
import Kernel.Proofs.KeyHandoffInteriorScheduler

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Schedule.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open FxState
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i k : Nat}
  {a b c : PlatformState} {p : Fin 16} {x : View} {pc ret : Addr}

abbrev Ctl (P : Check) : Check := fun k a c o => P k a c o ∧ RunControl a

theorem Ctl.checked {j : Nat} {o : StepObs} (he : EnvValid c6iMetalLayout e)
    (edge : Edge e sig j a c o) (h : Ctl (SaveCheck w e sig p) j a c o) (model : PlatformState) :
    Assembly.Slice.CheckedTick w e sig model j a c o :=
  ⟨⟨h.1.priv.1,h.2,h.1.run,h.1.modelReplay,.inl h.1.live.uart⟩,
    KeyHandoff.GuardCheck.save h.1 he edge⟩

end Kernel.Proofs.Direct.Schedule.Family
