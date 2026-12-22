import Kernel.Proofs.PrepMemoryStage

namespace Kernel.Proofs.Direct.PrepMemory

open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Elf Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open LoaderSpan

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {l : Loader} {w : InitialWorld} {e : PlatformEnv} {m r t : Ram}
variable {a p : Addr} {i : Nat} {bytes : ByteArray}

def low (p : Addr) := 0x20d210 ≤ p.toNat ∧ p.toNat < 0x1200000

theorem low_declared (w : InitialWorld) (hp : low p) : DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
  left
  change 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000
  unfold low at hp
  omega

structure Preserved (w : InitialWorld) (l : Loader) (m r : Ram) : Prop where
  scrub : ∀ p, required w l p → peek r p = some 0
  high : Frame c6iMetalLayout.ramfsPool.contains (installWorldPayloads w m) r
  kept : Frame (fun p => ¬ c6iMetalLayout.ramfsPool.contains p ∧ ¬ low p ∧ ¬ ScrubSourceByte w l p) m r
  safe : PrefixRamPreserved Kernel.Spec.PinnedKernel.pinnedKernel w l m r

theorem KeyPost.preserved (h : l.Valid w e m) (k : KeyPost w l m r) : Preserved w l m r := by
  refine ⟨?_,k.high,k.kept.mono (fun _ hp => ⟨hp.1,hp.2.2⟩),k.safe⟩
  rintro p ⟨⟨a,idx,inside⟩,_⟩
  obtain ⟨b,key⟩ := host h
  obtain rfl := Option.some.inj (key.source.symm.trans idx)
  have scrub := k.scrub
  rw [source_eq key] at scrub
  exact scrub p inside

theorem Preserved.lowWrite (k : Preserved w l m r)
    (outside : Frame (fun p => ¬ low p) r t) : Preserved w l m t := by
  refine ⟨fun p hp => (outside p fun hit => hp.2 (low_declared _ hit)).trans (k.scrub p hp),
    k.high.trans (outside.mono ?_), k.kept.trans (outside.mono fun _ hp => hp.2.1),
    transfer k.safe (outside.mono fun _ hp hit => hp (low_declared _ hit))⟩
  intro p hp
  have : 0x100000000 ≤ p.toNat := hp.1
  unfold low
  omega

def moveRoles (l : Loader) (w : InitialWorld) (r : Ram) : Ram :=
  let r := ramWriteBytes r 0x900000 (ramReadBytes r (source l 0) w.elfService.size)
  let r := ramWriteBytes r 0xb00000 (ramReadBytes r (source l 1) w.elfTools.size)
  ramWriteBytes r 0xd00000 (ramReadBytes r (source l 3) w.elfController.size)

def roleBlock (w : InitialWorld) (r : Ram) : Ram :=
  ramWriteBytes (ramWriteBytes (ramWriteBytes r 0x900000 w.elfService) 0xb00000 w.elfTools)
    0xd00000 w.elfController

theorem moveRoles_eq (hw : valid w) (h : l.Valid w e m) (d : KeyPost w l m r) :
    moveRoles l w (clearWorkspace r) = roleBlock w (clearWorkspace r) := by
  obtain ⟨_,s⟩ := service h
  obtain ⟨_,u⟩ := tools h
  obtain ⟨_,c⟩ := controller h
  have rs := d.afterClear s (by decide)
  have ru := d.afterClear u (by decide)
  have rc := d.afterClear c (by decide)
  have bs := hw.1.serviceElfValid.2.1
  have bt := hw.1.toolsElfValid.2.1
  have fs : (0x900000 : Addr).toNat + w.elfService.size ≤ 2^64 := by
    change 0x900000 + w.elfService.size ≤ 2^64
    omega
  have ft : (0xb00000 : Addr).toNat + w.elfTools.size ≤ 2^64 := by
    change 0xb00000 + w.elfTools.size ≤ 2^64
    omega
  have ru' := ru.after_bytes _ _ fs (u.service (.inl rfl))
  have rc' := (rc.after_bytes _ _ fs (c.service (.inr rfl))).after_bytes _ _ ft (c.tools rfl)
  unfold moveRoles
  dsimp only
  rw [source_eq s,source_eq u,source_eq c,rs.read,ru'.read,rc'.read]
  rfl

theorem roleBlock_frame (hw : valid w) (r : Ram) :
    Frame (Outside 0x900000 0xe80000) r (roleBlock w r) := by
  have bs := hw.1.serviceElfValid.2.1
  have bt := hw.1.toolsElfValid.2.1
  have bc := hw.1.controllerElfValid.2.1
  unfold roleBlock
  apply Frame.addBytes
  · exact outside_apart (by decide) (show 0xd00000 + w.elfController.size ≤ 0xe80000 by omega) (by decide)
  apply Frame.addBytes
  · exact outside_apart (by decide) (show 0xb00000 + w.elfTools.size ≤ 0xe80000 by omega) (by decide)
  exact Frame.bytes _ _ (outside_apart (by decide)
    (show 0x900000 + w.elfService.size ≤ 0xe80000 by omega) (by decide))

theorem moveRoles_post (hw : valid w) (h : l.Valid w e m) (d : KeyPost w l m r) :
    Preserved w l m (moveRoles l w (clearWorkspace r)) ∧
    ∀ s : Ram, Frame bootScratch.contains (clearWorkspace s) (moveRoles l w (clearWorkspace r)) := by
  rw [moveRoles_eq hw h d]
  have hf := roleBlock_frame hw (clearWorkspace r)
  refine ⟨(d.preserved h).lowWrite ?_,fun s => (clearWorkspace_same s r).trans (hf.mono ?_)⟩
  · refine Frame.trans ((clearWorkspace_frame r).mono ?_) (hf.mono ?_)
    · intro p hp hs
      apply hp
      change 0x803000 ≤ p.toNat ∧ p.toNat < 0x803000 + 4096 at hs
      unfold low
      omega
    · intro p hp
      unfold low at hp
      unfold Outside
      omega
  · intro p hp
    change 0x803000 ≤ p.toNat ∧ p.toNat < 0x803000 + 4096 at hp
    unfold Outside
    omega

end Kernel.Proofs.Direct.PrepMemory
