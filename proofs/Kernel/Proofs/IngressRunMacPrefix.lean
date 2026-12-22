import Kernel.Proofs.IngressRunStartupTick
import Kernel.Proofs.NicAdminMacUser

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {b x y : PlatformState} {k : Nat} {I : Invariant}

theorem Context.inFilterTick (ctx : Context I FilterControl w e rx sig b k x y)
    (inside : InFilter w e rx sig b k x y) : AtTick w e rx sig b k x y := by
  refine ⟨?_,fun _ _ left right => inside.retire ctx left right⟩
  intro user
  rw [inside.priv] at user
  contradiction

end Kernel.Proofs.Direct.RunIngress
