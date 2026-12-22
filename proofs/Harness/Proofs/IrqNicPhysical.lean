import Harness.Proofs.IrqNic
import Harness.Proofs.IrqPhysical

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.PacketFilter Harness.Spec.Runtime
open Channel NicSys
open _root_.JobChannel.HTTPS.Agent.Low.Direct (StackPart)

variable {v : Irq.View} {k l : Nat} {sp ret root ans buf len : Word}
  {slot : Fin 16} {cfg : FilterConfig} {P : Word → Prop}

def irqReadiness (r : KernelRun) (start sample : Nat) : Word :=
  let head := D r start rxHead 16
  if D r start online 32 = 0 then 0
  else boolWord (readyBit head (D r sample (rxCompletion head) 32))

end JobChannel.HTTPS.Agent.Low
