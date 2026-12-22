import Kernel.Proofs.PrepRamClear
import Kernel.Proofs.PrepMemoryPlaced

namespace Kernel.Proofs.Direct.PrepRam
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {m r original : Ram} {key : Addr} {s : GrubBoot.State}
  {w : InitialWorld} {l : Loader} {e : PlatformEnv}

theorem AtClear.outside (h : AtClear m key s) :
    Frame (fun p => Outside 0x20d20c 0x20d210 p ∧ ¬ PrepCert.Scratch p) m s.cpu.external := by
  refine Frame.trans ?_ (h.frame.mono fun _ hp => hp.2)
  apply away m 0x20d20c (0x800000#32) (by decide)
  intro p hp hit
  have apart := hit.1
  unfold Outside at apart
  unfold Window at hp
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem AtClear.placed (h : AtClear m key s) (input : l.Valid w e r)
    (k : PrepMemory.Placed w l e original m) : PrepMemory.Placed w l e original s.cpu.external := by
  apply k.frame
  apply h.outside.mono
  intro p hp
  have zone := hp.zone input
  have tags := hp.tags input
  unfold PrepMemory.away at zone
  unfold Outside PrepCert.Scratch
  omega

end Kernel.Proofs.Direct.PrepRam
