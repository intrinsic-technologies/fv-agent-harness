import Kernel.Proofs.ProcessRunChildVM
import Kernel.Proofs.UserImageRunPublicPage

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.Direct.ProcessRun
open Direct.Schedule (stackTF)
open Direct.UserImage (journal)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {D : Addr → Prop} {rs : Regs} {p c : Fin 16} {x : View}

def AtForkSchedule (rs : Regs) (p c : Fin 16) (x t : View) : Prop :=
  ∃ y : View, y.ram = copyRam x.ram ∧ ForkScheduled rs p c y t

end Kernel.Proofs.Direct.SlotModel.ProcessRun
