import Kernel.Proofs.RegistryPC

namespace Kernel.Proofs.Registry.PC.Mx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Direct
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
variable {a b c d : PlatformState} {o r : StepObs} {n : Nat} {x : View} {Q : View → Prop}

structure Fixed (pc : Addr) (op : Form) : Prop where
  site : SlotModel.Site pc op
  stable : ∀ s : X86.State Unit, (op.book s).MXCSR = s.MXCSR

theorem unchanged (s : X86.State Unit) : s.MXCSR = s.MXCSR := rfl

theorem mark (pc : Addr) (op : Form) (site : SlotModel.Site pc op)
    (ok : (pc == 0x202310) = false)
    (stable : ∀ s : X86.State Unit, (op.book s).MXCSR = s.MXCSR) : PC.Site Fixed pc op :=
  PC.stamp Fixed pc op ⟨site,stable⟩ ok

open Direct.SlotModel

end Kernel.Proofs.Registry.PC.Mx
