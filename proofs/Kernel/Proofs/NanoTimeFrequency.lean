import Kernel.Proofs.NanoTimeConvert
import Kernel.Proofs.PagingLayout

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NanoTime
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {b c : PlatformState} {i : Nat}

theorem freq_boot (hb : Booted pin w e b) : mhz b.cpu.external = 2900 := by
  have word : WordAt b.cpu.external 0x20d200 2900 :=
    Paging.layout_word hb (by decide) (by decide) (by decide +kernel)
  exact word.read

omit [Kernel.Proofs.NetworkConfig] in
theorem freq_frame {m n : Ram} (h : Frame inData m n) : mhz n = mhz m := by
  apply h.load
  refine ⟨by decide,by decide,?_⟩
  intro p lo hi
  unfold inData
  simp only [BitVec.reduceToNat] at lo hi
  omega

end Kernel.Proofs.Direct.NanoTime
