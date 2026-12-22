import Kernel.Proofs.DescriptorsTables
import Kernel.Proofs.Initial
import Kernel.Spec.Guarantees.AwsInterruptProfile

namespace Kernel.Proofs.Direct.Descriptors

open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {w : InitialWorld} {e : PlatformEnv} {b : PlatformState}

private theorem below {a : Addr} {n : Nat} (lo : a.toNat + n ≤ 0x1200000) :
    Apart Area a n :=
  ⟨by omega, fun _ hp => .inr (Nat.le_trans lo hp.1)⟩

private theorem above {a : Addr} {n : Nat} (hi : 0x1208000 ≤ a.toNat ∧ a.toNat + n ≤ 2^64) :
    Apart Area a n :=
  ⟨hi.2, fun _ hp => .inl (Nat.lt_of_lt_of_le hp.2 hi.1)⟩

private theorem modules (hw : valid w) (k : Nat) (m : Ram) :
    Frame Area m (installBootModules w 0x802000 k m).1 := by
  have hc : Apart Area 0xd00000 w.elfController.size := by
    have size := hw.1.controllerElfValid.2.1
    exact below (show 0xd00000 + w.elfController.size ≤ 0x1200000 by omega)
  unfold installBootModules
  dsimp only
  apply Frame.addZeros (below (by decide))
  apply Frame.add32 (below (by decide))
  apply Frame.add32 (below (by decide))
  apply Frame.addBytes hc
  apply Frame.add32 (below (by decide))
  exact Frame.zeros _ (below (by decide))

theorem install [NetworkConfig] (hw : valid w) (e : PlatformEnv) (k : Nat) (m : Ram) :
    Installed (installBootTablesAndModules pin w e k m).1 := by
  have hs := hw.1.serviceElfValid.2.1
  have ht := hw.1.toolsElfValid.2.1
  have service : Apart Area 0x900000 w.elfService.size :=
    below (show 0x900000 + w.elfService.size ≤ 0x1200000 by omega)
  have tools : Apart Area 0xb00000 w.elfTools.size :=
    below (show 0xb00000 + w.elfTools.size ≤ 0x1200000 by omega)
  apply Installed.frame (tables_installed m)
  change Frame Area (tables m) (installBootTablesAndModules Kernel.Spec.PinnedKernel.pinnedKernel w e k m).1
  unfold installBootTablesAndModules
  rw [hw.1.layoutIsC6iMetal]
  dsimp only
  iterate 6 apply Frame.add32 (below (by decide))
  refine Frame.trans ?_ (modules hw k _)
  iterate 4 apply Frame.add32 (below (by decide))
  apply Frame.addBytes tools
  apply Frame.addBytes service
  apply Frame.add64 (below (by decide))
  apply Frame.addFold
  · intro i hi r
    have params : Apart Area 0x801000 32 := below (by decide)
    exact Frame.write _ _ _ ((params.sub i 1 (by decide) hi).not_mem (by decide))
  apply Frame.addRange (below (by decide))
  apply Frame.add64 (above (by decide))
  exact Frame.zeros _ (above (by decide))

theorem boot [NetworkConfig] (hb : Booted pin w e b) : Installed b.cpu.external := by
  obtain ⟨_, _, _, hr⟩ := (entry hb).memory
  rw [hr, installed, hb.1.1.layoutIsC6iMetal]
  apply Installed.frame (install (w := w) hb.1 e _ _)
  apply Frame.trans ((paging_frame _).mono ?_)
  · exact (payload_frame hb.1 _).mono (fun _ hp => .inl (Nat.lt_of_lt_of_le hp.2 (by decide)))
  · exact fun _ hp => .inl (Nat.lt_of_lt_of_le hp.2 (by decide))

theorem Area.declared {p : Addr} (h : Area p) : DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w p :=
  .inr (.inl ⟨h.1, Nat.lt_of_lt_of_le h.2 (by decide)⟩)

theorem Area.off_nmi {p : Addr} (h : Area p) : ¬ NmiFrameBytes awsInterruptProfile p :=
  fun hf => Nat.not_lt_of_ge (Nat.le_trans (by decide) hf.1) h.2

theorem Area.off_nic {p : Addr} (h : Area p) (hw : valid w) : ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
  unfold NicMemory
  rw [nic_addr hw]
  rintro (dma | bar)
  · exact Nat.not_lt_of_ge (Nat.le_trans (by decide) dma.1) h.2
  · exact Nat.not_lt_of_ge (Nat.le_trans (by decide) bar.1) h.2

theorem Installed.restore {m n : Ram} (hi : Installed m) (hw : valid w)
    (hf : Frame (fun p => DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w p ∧ ¬ NmiFrameBytes awsInterruptProfile p ∧
      ¬ NicAsyncDmaMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) m n) : Installed n :=
  hi.frame (hf.mono fun _ hp => ⟨hp.declared, hp.off_nmi,
    fun h => hp.off_nic hw (nicAsyncDmaMemory_subset_nicMemory hw.1.nicMmioBaseValid h)⟩)

end Kernel.Proofs.Direct.Descriptors
