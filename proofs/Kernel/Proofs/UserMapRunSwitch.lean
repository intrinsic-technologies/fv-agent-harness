import Kernel.Proofs.UserMapRunUnmap
import Kernel.Proofs.ScheduleRunSwitch

namespace Kernel.Proofs.Direct.UserMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Machine.Hardware Schedule.SlotMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem head_of_tree {s : Fin 16} {m : Ram} (h : UserState.Tree m s) : Head s m :=
  fun _ hp j => h.head hp j

end Kernel.Proofs.Direct.UserMap
