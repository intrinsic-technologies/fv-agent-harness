import Kernel.Proofs.NicExecIngressObserved
import Kernel.Proofs.PortCodecMacCommands
import Kernel.Proofs.HighCopySilentTarget

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

theorem historySilent : HistorySilent := by
  intro w e rx sig b k x y ctx pre history normal noCut silent
  obtain ⟨past,done,span,quiet⟩ := silent
  exact ctx.silentHistory pre history normal noCut past done span quiet

end Kernel.Proofs.Direct.RunIngress
