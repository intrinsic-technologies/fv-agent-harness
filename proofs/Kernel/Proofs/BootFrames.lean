import Kernel.Proofs.Write
import Kernel.Proofs.World

namespace Kernel.Proofs.Direct

open X86.Machine Kernel.Spec Kernel.Spec.Elf Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.World

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def Outside (l h : Nat) (p : Addr) := p.toNat < l ∨ h ≤ p.toNat

theorem outside_apart {l h : Nat} {a : Addr} {n : Nat} (lo : l ≤ a.toNat)
    (hi : a.toNat+n ≤ h) (bound : h ≤ 2^64) :
    Apart (Outside l h) a n := by
  refine ⟨by omega, ?_⟩
  intro p hp
  unfold Outside at hp
  omega

def Kept (p : Addr) : Prop :=
  p.toNat < 0x20d208 ∨ (0x1204069 ≤ p.toNat ∧ p.toNat < 0x1220000) ∨ 0x1240000 ≤ p.toNat

theorem kept_apart {a : Addr} {n : Nat}
    (h : (0x20d208 ≤ a.toNat ∧ a.toNat + n ≤ 0x1204069) ∨
         (0x1220000 ≤ a.toNat ∧ a.toNat + n ≤ 0x1240000)) : Apart Kept a n := by
  refine ⟨by omega, ?_⟩
  intro p hp
  unfold Kept at hp
  omega

namespace Frame

variable {P : Addr → Prop} {m m' : Ram}

theorem add16 {a : Addr} {v : UInt16} (s : Apart P a 2) (h : Frame P m m') :
    Frame P m (ramWriteU16 m' a v) := h.trans (u16 _ _ s)
theorem add32 {a : Addr} {v : UInt32} (s : Apart P a 4) (h : Frame P m m') :
    Frame P m (ramWriteU32 m' a v) := h.trans (u32 _ _ s)
theorem add64 {a : Addr} {v : Addr} (s : Apart P a 8) (h : Frame P m m') :
    Frame P m (ramWriteU64 m' a v) := h.trans (u64 _ _ s)
theorem addBytes {a : Addr} {bs : ByteArray} (s : Apart P a bs.size) (h : Frame P m m') :
    Frame P m (ramWriteBytes m' a bs) := h.trans (bytes _ _ s)
theorem addZeros {a : Addr} {n : Nat} (s : Apart P a n) (h : Frame P m m') :
    Frame P m (ramWriteZeros m' a n) := h.trans (zeros _ s)
theorem addRange {r : PhysRange} (s : Apart P r.base r.size) (h : Frame P m m') :
    Frame P m (zeroPhysRange r m') := h.trans (zero_range _ _ s)
theorem addFold {n : Nat} {f : (i : Nat) → i < n → Ram → Ram}
    (step : ∀ i hi r, Frame P r (f i hi r)) (h : Frame P m m') :
    Frame P m (Nat.fold n f m') := h.trans (fold _ _ step)
theorem addList {α : Type} {xs : List α} {f : Ram → α → Ram}
    (step : ∀ x ∈ xs, ∀ r, Frame P r (f r x)) (h : Frame P m m') :
    Frame P m (xs.foldl f m') := h.trans (list _ _ _ step)

end Frame

variable {w : InitialWorld}

theorem modules_frame (hw : valid w) (k : Nat) (m : Ram) :
    Frame Kept m (installBootModules w 0x802000#64 k m).1 := by
  have hcore := hw.1.controllerElfValid.2.1
  have hc : Apart Kept 0xd00000#64 w.elfController.size :=
    kept_apart (.inl ⟨by decide, show 0xd00000 + w.elfController.size ≤ 0x1204069 by omega⟩)
  unfold installBootModules
  dsimp only
  apply Frame.addZeros
  · exact kept_apart (by decide)
  apply Frame.add32
  · exact kept_apart (by decide)
  apply Frame.add32
  · exact kept_apart (by decide)
  apply Frame.addBytes hc
  apply Frame.add32
  · exact kept_apart (by decide)
  exact Frame.zeros _ (kept_apart (by decide))

theorem install_frame [NetworkConfig] (hw : valid w) (e : PlatformEnv) (k : Nat) (m : Ram) :
    Frame Kept m (installBootTablesAndModules pin w e k m).1 := by
  have hs := hw.1.serviceElfValid.2.1
  have ht := hw.1.toolsElfValid.2.1
  have s : Apart Kept 0x900000#64 w.elfService.size :=
    kept_apart (.inl ⟨by decide,show 0x900000+w.elfService.size ≤ 0x1204069 by omega⟩)
  have t : Apart Kept 0xb00000#64 w.elfTools.size :=
    kept_apart (.inl ⟨by decide,show 0xb00000+w.elfTools.size ≤ 0x1204069 by omega⟩)
  change Frame Kept m (installBootTablesAndModules Kernel.Spec.PinnedKernel.pinnedKernel w e k m).1
  unfold installBootTablesAndModules
  rw [hw.1.layoutIsC6iMetal]
  dsimp only
  apply Frame.add32
  · exact kept_apart (by decide)
  apply Frame.add32
  · exact kept_apart (by decide)
  apply Frame.add32
  · exact kept_apart (by decide)
  apply Frame.add32
  · exact kept_apart (by decide)
  apply Frame.add32
  · exact kept_apart (by decide)
  apply Frame.add32
  · exact kept_apart (by decide)
  refine Frame.trans ?_ (modules_frame hw k _)
  apply Frame.add32
  · exact kept_apart (by decide)
  apply Frame.add32
  · exact kept_apart (by decide)
  apply Frame.add32
  · exact kept_apart (by decide)
  apply Frame.add32
  · exact kept_apart (by decide)
  apply Frame.addBytes t
  apply Frame.addBytes s
  apply Frame.add64
  · exact kept_apart (by decide)
  apply Frame.addFold
  · intro i hi r
    have a : Apart Kept 0x801000#64 32 := kept_apart (by decide)
    exact Frame.write _ _ _ ((a.sub i 1 (by decide) hi).not_mem (by decide))
  apply Frame.addRange
  · exact kept_apart (by decide)
  apply Frame.add64
  · exact kept_apart (by decide)
  apply Frame.addZeros
  · exact kept_apart (by decide)
  apply Frame.addFold
  · intro i hi r
    have a : Apart Kept 0x1202068#64 8193 := kept_apart (by decide)
    exact Frame.write _ _ _ ((a.sub i 1 (by decide) hi).not_mem (by decide))
  apply Frame.add16
  · exact kept_apart (by decide)
  apply Frame.add64
  · exact kept_apart (by decide)
  apply Frame.add64
  · exact kept_apart (by decide)
  apply Frame.add64
  · exact kept_apart (by decide)
  apply Frame.addZeros
  · exact kept_apart (by decide)
  apply Frame.addList
  · intro v _ r
    have a : Apart Kept 0x1201000#64 4096 := kept_apart (by decide)
    have sub := a.sub (16*v.val) 16 (by decide) (by omega)
    apply Frame.add64 (sub.sub 8 8 (by decide) (by decide))
    exact Frame.u64 _ _ (sub.first 8 (by decide))
  apply Frame.addZeros
  · exact kept_apart (by decide)
  apply Frame.list
  intro i hi r
  have h : i < 8 := List.mem_range.mp hi
  have a : Apart Kept 0x1200000#64 64 := kept_apart (by decide)
  exact Frame.u64 _ _ (a.sub (8*i) 8 (by decide) (by omega))

abbrev OutPT := Outside 0x1a00000 0x21a00000

theorem paging_frame (m : Ram) :
    Frame OutPT m (installBootPageTables c6iMetalLayout m) := by
  unfold installBootPageTables
  dsimp only
  apply Frame.addFold
  · intro i hi r
    have h : Apart OutPT 0x2200000#64 (8 * (252*512*512)) :=
      outside_apart (by decide) (by decide) (by decide)
    exact Frame.u64 _ _ (h.sub (8*i) 8 (by decide) (by omega))
  apply Frame.addFold
  · intro i hi r
    have h : Apart OutPT 0x2100000#64 (0x1000*4 + 8*(252*512)) :=
      outside_apart (by decide) (by decide) (by decide)
    exact Frame.u64 _ _ (h.sub (0x1000*4+8*i) 8 (by decide) (by omega))
  apply Frame.addFold
  · intro i hi r
    have h : Apart OutPT 0x1a02000#64 (8*256) :=
      outside_apart (by decide) (by decide) (by decide)
    exact Frame.u64 _ _ (h.sub (8*(4+i)) 8 (by decide) (by omega))
  apply Frame.add64
  · exact outside_apart (by decide) (by decide) (by decide)
  apply Frame.addFold
  · intro i hi r
    have h : Apart OutPT 0x1a10000#64 (8*(512*512)) :=
      outside_apart (by decide) (by decide) (by decide)
    exact Frame.u64 _ _ (h.sub (8*i) 8 (by decide) (by omega))
  apply Frame.addFold
  · intro i hi r
    have h : Apart OutPT 0x1a04000#64 (8*512) :=
      outside_apart (by decide) (by decide) (by decide)
    exact Frame.u64 _ _ (h.sub (8*i) 8 (by decide) (by omega))
  apply Frame.addFold
  · intro i hi r
    have h : Apart OutPT 0x1a01000#64 8 := outside_apart (by decide) (by decide) (by decide)
    exact Frame.u64 _ _ (h.sub (8*i) 8 (by decide) (by omega))
  apply Frame.add64
  · exact outside_apart (by decide) (by decide) (by decide)
  exact Frame.zero_range _ _ (outside_apart (by decide) (by decide) (by decide))

end Kernel.Proofs.Direct
