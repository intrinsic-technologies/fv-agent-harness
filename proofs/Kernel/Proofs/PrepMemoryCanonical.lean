import Kernel.Proofs.PrepMemoryMeta
import Kernel.Proofs.Initial

noncomputable section

namespace Kernel.Proofs.Direct.PrepMemory
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Elf
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open LoaderSpan

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {l : Loader} {w : InitialWorld} {e : PlatformEnv} {m r : Ram}

def tags (r : Ram) : Ram :=
  ramWriteU32 (ramWriteU32 r Kernel.Spec.PinnedKernel.pinnedKernel.bootMbMagicAddr 0x2badb002)
    Kernel.Spec.PinnedKernel.pinnedKernel.bootMbInfoAddr 0x800000

theorem tags_frame (r : Ram) : Frame low r (tags r) := by
  unfold tags
  apply Frame.add32
  · refine ⟨by decide,?_⟩
    intro p hp
    exact .inr hp.1
  apply Frame.u32
  refine ⟨by decide,?_⟩
  intro p hp
  exact .inr (Nat.le_trans (by decide : 0x20d208+4 ≤ 0x20d210) hp.1)

def installerTail (w : InitialWorld) (e : PlatformEnv) (r : Ram) : Ram :=
  let r := firstRecords w (firstPair w (params e (blank r)))
  let (r,count) := installBootModules w 0x802000 (bootSecretKeyLen w) r
  let r := ramWriteU32 r 0x800000 12
  let r := ramWriteU32 r 0x800010 0x801000
  let r := ramWriteU32 r 0x800014 count
  tags (ramWriteU32 r 0x800018 0x802000)

theorem installerTail_eq (w : InitialWorld) (e : PlatformEnv) (r : Ram) :
    installerTail w e r = tags (interleaved w e (blank r)) := rfl

theorem install_tail [NetworkConfig] (hw : valid w) (e : PlatformEnv) (r : Ram) :
    ∃ t, (installBootTablesAndModules pin w e (bootSecretKeyLen w) r).1 = installerTail w e t := by
  change ∃ t, (installBootTablesAndModules Kernel.Spec.PinnedKernel.pinnedKernel w e (bootSecretKeyLen w) r).1 =
    installerTail w e t
  unfold installBootTablesAndModules
  rw [hw.1.layoutIsC6iMetal]
  dsimp only
  generalize ramWriteU64 _ _ Kernel.Spec.PinnedKernel.pinnedKernel.bootHaltRip = t
  refine ⟨t,?_⟩
  -- Expose matching writes on both sides before comparing the resulting RAM.
  dsimp only [installerTail, firstRecords, firstPair, params, blank, put, tags,
    installBootModules, bootScratch]
  rfl

def prepared (l : Loader) (w : InitialWorld) (e : PlatformEnv) (m : Ram) : Ram :=
  metadata w e (relocateAll l w m)

theorem prepared_preserved (hw : valid w) (h : l.Valid w e m) :
    Preserved w l m (prepared l w e m) := by
  apply (relocateAll_post hw h).1.lowWrite
  apply ((metadata_region w e).outside _).mono
  intro p hp hit
  apply hp
  unfold low
  unfold metaArea at hit
  omega

theorem prepared_area [NetworkConfig] (hw : valid w) (h : l.Valid w e m) (r : Ram) :
    Frame low (installBootTablesAndModules pin w e (bootSecretKeyLen w) r).1
      (prepared l w e m) := by
  obtain ⟨t,eq⟩ := install_tail hw e r
  rw [eq,installerTail_eq,metadata_eq hw]
  intro p hp
  exact ((metadata_region w e).frame ((relocateAll_post hw h).2 t) p hp).trans
    (tags_frame _ p hp).symm

theorem prepared_installed [NetworkConfig] (hw : valid w) (h : l.Valid w e m) (r : Ram) :
    Frame low (installed w e r) (prepared l w e m) := by
  unfold installed
  rw [hw.1.layoutIsC6iMetal]
  intro p hp
  have outside : OutPT p := .inl (Nat.lt_trans hp.2 (by decide))
  have under : p.toNat < 0x100000000 := Nat.lt_trans hp.2 (by decide)
  rw [payload_frame hw _ p (.inl under),paging_frame _ p outside]
  exact prepared_area hw h _ p hp

end Kernel.Proofs.Direct.PrepMemory
