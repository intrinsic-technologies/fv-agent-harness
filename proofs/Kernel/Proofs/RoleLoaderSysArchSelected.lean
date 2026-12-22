import Kernel.Proofs.RoleLoaderSysArchSegments
import Kernel.Proofs.SlotModelSelected
import Kernel.Proofs.SlotModelReturnPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {b c : PlatformState} {gs : Bool} {v : Addr}
  {i : Fin 16}

theorem Selected.based (h : SlotModel.Selected w e i b) (p : BasePost w e gs v b c) :
    SlotModel.Selected w e i c := by
  have pt : Frame BootPT.area b.cpu.external c.cpu.external :=
    p.stable.mono fun _ hp => Direct.Inputs.stable h.ready.world (Direct.Inputs.tables hp)
  exact ⟨p.ready,p.kernel,h.system.transfer p.kept.regs,p.ready.image h.image pt,
    p.kept.root.trans h.root,SlotModel.memoryStable h.ready.world h.memory p.stable p.ready.backed,
    by rw [p.debugctl]; exact h.off⟩

end Kernel.Proofs.Direct.Schedule
