import Kernel.Proofs.ProcessFilesInitial
import Kernel.Proofs.ProcessFilesPhysical

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.Statement Kernel.Spec.Guarantees
open ProcessView.Files (Applied)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {i : Fin 16} {j t : Nat} {ip : Addr} {m n : Ram}

theorem Initial.metadata (h : Initial m) (fr : Frame FsRun.Metadata m n) : Initial n :=
  h.frame (fr.mono fun _ hp => .inr ⟨hp.1,by have := hp.2.1; omega⟩)

end Kernel.Proofs.Direct.ProcessFiles
