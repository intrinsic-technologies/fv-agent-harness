import Kernel.Proofs.FamilyVectorIOParkPhysBase
import Kernel.Proofs.NicAdminMacWriteRxCheck
import Kernel.Proofs.NicAdminMacWriteClosed

keep_read SlotModel.VectorIO.Writev.writevParkTypedOf

namespace Kernel.Proofs.Direct.SlotModel.VectorIO.Writev
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false

theorem writeFileCallsPhys :
    SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.SysTransition.WriteFileCalls :=
  fun hw Ci src => DwordCompare.Write.fileCallsPhys hw Ci src

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a : PlatformState} {u : Option (Fin 16)} {ret : Addr} {idle flag : Bool}
  {first n k j : Nat}

end Kernel.Proofs.Direct.SlotModel.VectorIO.Writev
