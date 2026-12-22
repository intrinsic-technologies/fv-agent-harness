import Kernel.Proofs.SlotModelHistoryCut
import Kernel.Proofs.RunServiceRingRule
import Kernel.Proofs.RunServiceCpuDma

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.History
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {h j k l n : Nat} {a b c : PlatformState} {i : Fin 16} {ip r : Addr} {o : StepObs}

namespace Scheduled
variable (out : Scheduled w e sig b j i ip k a n r l c)
include out

theorem files : Frame Registry.fileBytes a.cpu.external c.cpu.external :=
  out.path.fold (fun _ z => Frame Registry.fileBytes a.cpu.external z.cpu.external)
    (.refl _) fun _ _ _ _ prev _ step => prev.trans step.files

theorem tables (old : UserRun.TableFrame b a) : UserRun.TableFrame b c :=
  Frame.trans old out.dispatch.descriptors

end Scheduled

end Kernel.Proofs.Direct.SlotModel.SysTransition.History
