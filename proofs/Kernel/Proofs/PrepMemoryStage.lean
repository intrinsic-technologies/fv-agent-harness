import Kernel.Proofs.PrepMemoryKey

namespace Kernel.Proofs.Direct.PrepMemory

open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Elf Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open LoaderSpan

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {l : Loader} {w : InitialWorld} {e : PlatformEnv} {m r t : Ram}
variable {a p : Addr} {i : Nat} {bytes : ByteArray}

def clearWorkspace (r : Ram) : Ram :=
  ramWriteZeros r 0x803000 4096

theorem clearWorkspace_frame (r : Ram) :
    Frame (fun p => ¬ bootScratch.contains p) r (clearWorkspace r) := by
  unfold clearWorkspace
  apply Frame.zeros
  refine ⟨by decide, ?_⟩
  intro p hp
  change ¬ (0x803000 ≤ p.toNat ∧ p.toNat < 0x803000 + 4096) at hp
  change p.toNat < 0x803000 ∨ 0x803000 + 4096 ≤ p.toNat
  omega

theorem clearWorkspace_same (m r : Ram) :
    Frame bootScratch.contains (clearWorkspace m) (clearWorkspace r) := by
  intro p hp
  exact (zeroed_write r _ _ (by decide : (0x803000#64).toNat + 4096 ≤ 2^64) p hp).trans
    (zeroed_write m _ _ (by decide : (0x803000#64).toNat + 4096 ≤ 2^64) p hp).symm

theorem KeyPost.afterClear (k : KeyPost w l m r) (x : Module l w m i a bytes) (ne : i ≠ 2) :
    Contents (clearWorkspace r) a bytes :=
  (k.later x ne).after_zeros 0x803000 4096 (by decide) x.stage

end Kernel.Proofs.Direct.PrepMemory
