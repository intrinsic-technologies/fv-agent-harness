import Kernel.Proofs.SysTransitionReadTrapXK
import Kernel.Proofs.NicAdminMacWriteClosed

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.SlotModel.NanoTime.Sys (WithControl)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {n k j : Nat} {a b c base : PlatformState} {i : Fin 16} {s ret : Addr} {o : StepObs} {p : Addr}
  {J : Addr → UInt8 → Prop} {R : Resume.Post} {u : Option (Fin 16)} {idle flag : Bool}
  {first : Nat} {x : PlatformState} {D : Addr → Prop} {K : Addr → Prop}

theorem CodeCheck.dropReadsX (h : CodeCheck D J w e sig (WithRx (TameKcR C K e sig)) k b c o) :
    CodeCheck D J w e sig (WithRx (TameKc K e sig)) k b c o :=
  ⟨⟨h.1.1,⟨h.1.2.1.1,h.1.2.2⟩⟩,h.2⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
