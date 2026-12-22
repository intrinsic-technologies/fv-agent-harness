import Kernel.Proofs.SlotModelPrior
import Kernel.Proofs.SlotModelUser
import Kernel.Proofs.UserRunReady
import Kernel.Proofs.UserRunLanding
import Kernel.Proofs.SlotModelTables

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {j k n : Nat}
variable {a b c : PlatformState} {i : Fin 16} {f : Addr} {x : View} {Q : View → Prop}

theorem Returned.readyAt (h : Returned w b i x f c) (data : UserAccess.OrdinaryData c.cpu) :
    UserRun.Ready i c := by
  refine ⟨h.source,data,?_,?_,?_⟩
  · rw [h.ss]
    exact .loaded (d := 0x00cff3000000ffff) rfl rfl rfl
  · rw [h.ss]; rfl
  · rw [h.ss]; rfl

theorem Returned.ready (h : Returned w b i x f c) (data : UserAccess.OrdinaryData b.cpu) :
    UserRun.Ready i c :=
  h.readyAt (h.data.ordinary data)

theorem Returned.conditions (h : Returned w b i x f c) (hw : valid w)
    (mx : FxState.ValidMXCSR b.cpu.MXCSR) (prior : UserRun.Prior sig j c)
    (gdt : WordAt b.cpu.external 0x1200018 0x00cf13000000ffff) :
    UserRun.Conditions w sig j c := by
  refine ⟨h.support,⟨?_,?_,?_⟩,prior,(h.descriptors hw).gdt gdt⟩
  · rw [h.ss]; rfl
  · rw [h.ss]; rfl
  · rw [h.mxcsr]; exact mx

end Kernel.Proofs.Direct.SlotModel
