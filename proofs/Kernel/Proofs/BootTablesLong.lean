import Kernel.Proofs.BootFrames
import Kernel.Proofs.BootTables
import Kernel.Spec.GrubBoot

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace BootPT
variable {m r : Ram}

theorem early_frame (m : Ram) : Frame area m (GrubBoot.earlyIdt pin m) := by
  unfold GrubBoot.earlyIdt
  dsimp only
  apply Frame.add32
  · exact ⟨by decide,fun p hp => .inr (Nat.le_trans (by decide) hp.1)⟩
  apply Frame.add16
  · exact ⟨by decide,fun p hp => .inr (Nat.le_trans (by decide) hp.1)⟩
  apply Frame.add64
  · exact ⟨by decide,fun p hp => .inr (Nat.le_trans (by decide) hp.1)⟩
  apply Frame.add64
  · exact ⟨by decide,fun p hp => .inr (Nat.le_trans (by decide) hp.1)⟩
  exact Frame.zeros _ ⟨by decide,fun p hp => .inr (Nat.le_trans (by decide) hp.1)⟩

theorem for_long {l : GrubBoot.Loader} {e : PlatformEnv} {cpu : X86.State Ram}
    (h : GrubBoot.LongEntry pin l e cpu) : Ready cpu.external := by
  obtain ⟨_,_,_,_,_,_,he⟩ := h
  have hm := congrArg (fun s : X86.State Ram => s.external) he
  rw [hm]
  change Ready (GrubBoot.earlyIdt pin _)
  exact (install _).frame (early_frame _)
end BootPT
end Kernel.Proofs.Direct
