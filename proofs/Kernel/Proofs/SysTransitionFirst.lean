import Kernel.Proofs.SysTransitionResume
import Kernel.Proofs.SlotModelUser
import Kernel.Proofs.UserRunReady
import Kernel.Proofs.ScheduleRunCr3

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.Schedule (procTF active_slot)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b c boot : PlatformState}
  {x y : View} {i : Fin 16} {ret : Addr} {j k t : Nat}

theorem FastResult.ready (h : FastResult w b i ret x c)
    (data : UserAccess.OrdinaryData b.cpu) : UserRun.Ready i c ∧ UserRun.Support w c := by
  obtain ⟨_,_,_,_,q⟩ := h.last
  refine ⟨⟨q.source,h.data.ordinary data,?_,?_,?_⟩,q.support⟩
  · rw [q.ss]
    exact .loaded (d := 0x00cff3000000ffff) rfl rfl rfl
  · rw [q.ss]; rfl
  · rw [q.ss]; rfl

end Kernel.Proofs.Direct.SlotModel.SysTransition
