import Kernel.Proofs.RoleLoaderImage

namespace Kernel.Proofs.Direct.RoleLoader
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Elf Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {w : InitialWorld} {m t : Ram} {b : PlatformState} {e : PlatformEnv}

def Earlier (p : Addr) : Prop :=
  (0x802000 ≤ p.toNat ∧ p.toNat < 0x802018) ∨ (0x900000 ≤ p.toNat ∧ p.toNat < 0xc80000)

theorem earlier_apart {a : Addr} {n : Nat}
    (h : (0x802018 ≤ a.toNat ∧ a.toNat + n ≤ 0x900000) ∨
         (0xc80000 ≤ a.toNat ∧ a.toNat + n ≤ 2^64)) : Apart Earlier a n := by
  refine ⟨by omega,?_⟩
  intro p hp
  unfold Earlier at hp
  omega

theorem area_apart {a : Addr} {n : Nat}
    (h : a.toNat + n ≤ 0x802000 ∨ (0x802040 ≤ a.toNat ∧ a.toNat + n ≤ 0x900000)) :
    Apart Area a n := by
  refine ⟨by omega,?_⟩
  intro p hp
  unfold Area at hp
  omega

def putCore (w : InitialWorld) (k : Nat) (m : Ram) : Ram :=
  putDesc w .core
    (ramWriteBytes (ramWriteU32 (ramWriteZeros m 0x802020 32) 0x802024 k.toUInt32)
      0xd00000 w.elfController)

theorem putCore_preserves (hw : valid w) (k : Nat) (m : Ram) :
    Frame Earlier m (putCore w k m) := by
  have hc := hw.1.controllerElfValid.2.1
  have sep : Apart Earlier 0xd00000 w.elfController.size :=
    earlier_apart (.inr ⟨by decide,show 0xd00000 + w.elfController.size ≤ 2^64 by omega⟩)
  unfold putCore
  refine Frame.trans ?_ (putDesc_frame w _ (earlier_apart (by decide)))
  apply Frame.addBytes sep
  apply Frame.add32 (earlier_apart (by decide))
  exact Frame.zeros _ (earlier_apart (by decide))

theorem putCore_images (hw : valid w) (k : Nat) (m : Ram) (r : Role) :
    Image w r (putCore w k (firstPair w m)) := by
  have before := firstPair_images hw m
  have keep := putCore_preserves hw k (firstPair w m)
  cases r with
  | service =>
    refine before.1.frame (keep.mono ?_)
    intro p hp
    simp [Region,Role.desc,Role.source,Earlier] at hp ⊢
    omega
  | tools =>
    refine before.2.frame (keep.mono ?_)
    intro p hp
    simp [Region,Role.desc,Role.source,Earlier] at hp ⊢
    omega
  | core =>
    have hc := hw.1.controllerElfValid.2.1
    exact putDesc_image (r := .core) hw (LoaderSpan.written _ _ _
      (show 0xd00000 + w.elfController.size ≤ 2^64 by omega))

theorem private_frame (_hw : valid w) (k : Nat) (m : Ram) :
    Frame Area (putCore w k m) (installBootModules w 0x802000 k m).1 := by
  unfold installBootModules
  dsimp only
  exact Frame.zeros _ (area_apart (by decide))

theorem staged_images (hw : valid w) (k : Nat) (m : Ram) (r : Role) :
    Image w r (installBootModules w 0x802000 k (firstPair w m)).1 :=
  (putCore_images hw k m r).frame ((private_frame hw k _).mono (region_area r))

theorem installed_images [NetworkConfig] (hw : valid w) (e : PlatformEnv) (k : Nat) (m : Ram) (r : Role) :
    Image w r (installBootTablesAndModules pin w e k m).1 := by
  change Image w r (installBootTablesAndModules Kernel.Spec.PinnedKernel.pinnedKernel w e k m).1
  unfold installBootTablesAndModules
  rw [hw.1.layoutIsC6iMetal]
  dsimp only
  iterate 6
    refine Image.frame ?_ ((Frame.u32 _ _ (area_apart (by decide))).mono (region_area r))
  exact staged_images hw k _ r

theorem boot_modules [NetworkConfig] (hb : Booted pin w e b) (r : Role) : Image w r b.cpu.external := by
  obtain ⟨_,_,_,hr⟩ := (entry hb).memory
  rw [hr,installed,hb.1.1.layoutIsC6iMetal]
  refine Image.frame (Image.frame (installed_images hb.1 e _ _ r) ((paging_frame _).mono ?_))
    ((payload_frame hb.1 _).mono ?_)
  · intro p hp
    have := region_area r p hp
    unfold Area at this
    unfold OutPT Outside
    omega
  · intro p hp
    have := region_area r p hp
    unfold Area at this
    omega

theorem Image.arguments {r : Role} (h : Image w r m) :
    let lo := memLoad m r.desc 32
    let hi := memLoad m (r.desc + 4) 32
    lo.toNat = 0x900000 + r.slot.val * 0x200000 ∧
    lo.toNat < hi.toNat ∧
    (hi - lo).toNat = (r.bytes w).size ∧
    (hi - lo).toNat < 0x180001 := by
  have hlo := h.elf.1
  have hhi := h.elf.2.1
  have hs := r.bounds.2.2.2
  have hslot : r.source.toNat = 0x900000 + r.slot.val * 0x200000 := by
    cases r <;> decide
  dsimp only
  rw [h.low.ram rfl,h.high.ram rfl]
  have heq : (BitVec.ofNat 32 (r.source.toNat + (r.bytes w).size)).toNat =
      r.source.toNat + (r.bytes w).size := Nat.mod_eq_of_lt (by omega)
  have hbase : (BitVec.ofNat 32 r.source.toNat).toNat = r.source.toNat :=
    Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)),heq,hbase]
  omega

end Kernel.Proofs.Direct.RoleLoader
