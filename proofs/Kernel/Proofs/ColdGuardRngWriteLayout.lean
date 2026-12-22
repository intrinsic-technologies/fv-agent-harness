import Kernel.Proofs.PagingLayout

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {m n : Ram} {i : Nat}

def LayoutWord (m : Ram) := memLoad m 0x20d008 64 = bump (43 * 2^30)

theorem LayoutWord.boot (hb : Booted pin w e b) : LayoutWord b.cpu.external := by
  have value : WordAt b.cpu.external 0x20d008 (bump (43 * 2^30)) :=
    Paging.layout_word hb (by decide) (by decide) (by decide +kernel)
  exact value.read

omit [Kernel.Proofs.NetworkConfig] in
theorem LayoutWord.frame (h : LayoutWord m) (keep : Frame (Window 0x20d008 8) m n) :
    LayoutWord n := by
  exact (keep.load (a := 0x20d008) (n := 64)
    ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩).trans h

end Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
