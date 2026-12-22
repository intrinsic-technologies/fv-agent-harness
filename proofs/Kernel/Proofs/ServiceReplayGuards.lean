import Kernel.Proofs.ServiceReplayMemory
import Kernel.Proofs.ServiceReplayStep

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Proofs.Checked.Ena
set_option autoImplicit false

theorem Guards.replay {cfg : Config} {d : Device} {m other : Ram} {i : Input}
    (h : Guards cfg d m i) (dma : cfg.dma = Kernel.Spec.Layout.c6iMetalLayout.nicDma)
    (agree : Service.Memory cfg other m) (f : Option ByteArray) : Replay cfg d other f i :=
  Service.Replay.atInput (h.agree dma agree) dma f

end Kernel.Proofs.Direct.DmaRun
