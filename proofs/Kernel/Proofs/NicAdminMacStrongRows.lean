import Kernel.Proofs.AssemblyStrongTick
import Kernel.Proofs.FamilyVmTyped
import Kernel.Proofs.NicAdminMacStrongTail
import Kernel.Proofs.RoleLoaderSysArchAnswer
import Kernel.Proofs.AssemblySliceRefusedTyped

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Mac
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (StrongTick StrongCosted RowWith AnswerStop)
open SlotModel.UserAlloc.Vm (MunmapTick)
open RunGuardCold.SysArch (ArchStep)
open BootPair (VisitAt)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k : Nat} {o : StepObs}

theorem strongArch (s : ArchStep w e sig k x y o) (edge : Edge e sig k x y o) :
    StrongTick w e sig b k x y o :=
  ⟨checkedArch s edge,pairedArch s⟩

theorem strongExit {i : Fin 16} {f : Addr} (s : SlotModel.SysTransition.ExitRecord w e sig i f k x y o) :
    StrongTick w e sig b k x y o :=
  ⟨checkedExit s,pairedExit s⟩

end Kernel.Proofs.Direct.NicAdmin.Mac
