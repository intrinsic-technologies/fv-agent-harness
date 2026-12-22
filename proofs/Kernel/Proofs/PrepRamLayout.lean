import Kernel.Proofs.Image
import Kernel.Proofs.LoaderSpanEntry
import Kernel.Proofs.Words

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepRam
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Statement
open Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

private theorem loaded_poolBase (raw : Ram) : WordAt (loaded raw) 0x20d000 0x100000000 := by
  have elf : ∀ i : Fin 8, pinnedByte (0xe000+i.val) = octet 0x100000000 i.val := by decide +kernel
  intro i hi
  have bytes := peek_fixed_window (r := loaded raw) (a := 0x20d000) (n := 8) (by decide)
    (by decide) (fun p lo up => peek_loaded_file raw _ (.inr (.inr (by unfold inData; omega))))
    (by intro j hj; unfold Kernel.Spec.Guarantees.configurable Kernel.Spec.Guarantees.filterOffset; omega) i hi
  exact bytes.trans (congrArg some (elf ⟨i,hi⟩))

private theorem beforeIdt (m : Ram) :
    Frame (Outside 0x20d208 0x21a00000) m (earlyIdt pin m) := by
  unfold earlyIdt
  dsimp only
  apply Frame.add32 (outside_apart (by decide) (by decide) (by decide))
  apply Frame.add16 (outside_apart (by decide) (by decide) (by decide))
  apply Frame.add64 (outside_apart (by decide) (by decide) (by decide))
  apply Frame.add64 (outside_apart (by decide) (by decide) (by decide))
  exact Frame.zeros _ (outside_apart (by decide) (by decide) (by decide))

theorem long_poolBase {l : Loader} {e : PlatformEnv} {s : RamState}
    (entry : LongEntry pin l e s) : WordAt s.external 0x20d000 0x100000000 := by
  obtain ⟨raw,out,_,_,_,load,he⟩ := entry
  change Elf.loadElf64 image c6iMetalLayout.kernelCode raw =
    some (out,KernelLinkMap.pinned.elfEntryPc) at load
  rw [load_selected] at load
  have eq := congrArg (fun x : Ram × Addr => x.1) (Option.some.inj load)
  change loaded raw = out at eq
  subst out
  rw [congrArg (fun x : RamState => x.external) he]
  have info : pin.bootMbInfoAddr = Kernel.Spec.PinnedKernel.pinnedBootMbInfoAddr := rfl
  have magic : pin.bootMbMagicAddr = Kernel.Spec.PinnedKernel.pinnedBootMbMagicAddr := rfl
  refine (loaded_poolBase raw).frame (P := Outside 0x20d208 0x21a00000) ?_ ?_
  · refine Frame.trans ?_ (beforeIdt _)
    have apart : ∀ p, Outside 0x20d208 0x21a00000 p → OutPT p := by
      intro p hp
      unfold OutPT Outside at *
      omega
    refine Frame.trans ?_ ((paging_frame _).mono apart)
    apply Frame.addRange (outside_apart (by decide) (by decide) (by decide))
    apply Frame.addBytes
    · rw [LoaderSpan.read_size]
      exact outside_apart (by decide) (by decide) (by decide)
    apply Frame.add32 (outside_apart (by rw [info]; decide) (by rw [info]; decide) (by decide))
    exact Frame.u32 _ _ (outside_apart (by rw [magic]; decide) (by rw [magic]; decide) (by decide))
  · intro i hi
    left
    rw [addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)]
    simp only [BitVec.reduceToNat]
    omega

end Kernel.Proofs.Direct.PrepRam
