import Kernel.Proofs.FsRunFileFields
import Kernel.Proofs.SlotModelHistoryClock
import Kernel.Proofs.RunServiceRegistration
import Kernel.Proofs.ProcessDescriptorsHistory

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.History
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 250000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {j k l n h : Nat} {a b c : PlatformState} {i : Fin 16} {ip r : Addr}

namespace Scheduled
variable (out : Scheduled w e sig b j i ip k a n r l c)
include out

theorem withDevice (old : Assembly.Commons w e sig b k a)
    (device : Assembly.Device w e sig b l c) : Assembly.Commons w e sig b l c := by
  obtain ⟨files,balanced,ends,_⟩ := Direct.FsRun.file_fields old.files old.balanced old.ends
    out.files out.queued.selected.ready.present
  obtain ⟨owner,channels⟩ := old.channels
  exact ⟨out.roles old.roles,⟨owner,out.channels old.roles channels⟩,files,balanced,ends,
    out.tables old.tables,out.queued.selected.memory,device,
    ProcessDescriptors.Fixed.scheduled out old.fixed⟩

end Scheduled

end Kernel.Proofs.Direct.SlotModel.SysTransition.History
