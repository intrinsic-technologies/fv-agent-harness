import Kernel.Proofs.FamilyVectorIOPlanSeg

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false

abbrev OutSeg (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (C : Prop)
    (J : Addr → UInt8 → Prop) : Check :=
  SlotModel.SysTransition.CodeCheck (fun _ => False) J w e sig
    (SlotModel.SysTransition.TameKcR C
      (SlotModel.SysTransition.NonRow SlotModel.SysTransition.ParkKeep) e sig)

end Kernel.Proofs.Direct.ProcessOutside
