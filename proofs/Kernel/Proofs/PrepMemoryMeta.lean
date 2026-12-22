import Kernel.Proofs.PrepMemoryGaps

namespace Kernel.Proofs.Direct.PrepMemory
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Elf
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open LoaderSpan

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

structure Region (P : Addr → Prop) (f : Ram → Ram) : Prop where
  outside : ∀ m, Frame (fun p => ¬ P p) m (f m)
  same : ∀ {m r p}, peek m p = peek r p → peek (f m) p = peek (f r) p

namespace Region
variable {P Q : Addr → Prop} {f g : Ram → Ram} {a : Addr} {n : Nat} {m r : Ram}

theorem frame (hf : Region P f) (h : Frame Q m r) : Frame Q (f m) (f r) :=
  fun p hp => hf.same (h p hp)

theorem comp (hg : Region P g) (hf : Region P f) : Region P (fun r => g (f r)) :=
  ⟨fun r => (hf.outside r).trans (hg.outside _),fun h => hg.same (hf.same h)⟩

theorem commute (hf : Region P f) (hg : Region (fun p => ¬ P p) g) (r : Ram) :
    g (f r) = f (g r) := by
  apply Std.ExtHashMap.ext_getElem?
  intro p
  change peek _ p = peek _ p
  by_cases hit : P p
  · have h := not_not_intro hit
    exact (hg.outside _ p h).trans (hf.same (hg.outside _ p h).symm)
  · exact (hg.same (hf.outside _ p hit)).trans (hf.outside _ p hit).symm

theorem u32 (a : Addr) (v : UInt32) (sep : Apart (fun p => ¬ P p) a 4) :
    Region P (fun r => ramWriteU32 r a v) := by
  refine ⟨fun m => Frame.u32 m v sep,?_⟩
  intro m r p hp
  simp only [ramWriteU32,ramWriteU16,peek_write,hp]

theorem u64 (a v : Addr) (sep : Apart (fun p => ¬ P p) a 8) :
    Region P (fun r => ramWriteU64 r a v) := by
  refine ⟨fun m => Frame.u64 m v sep,?_⟩
  intro m r p hp
  simp only [ramWriteU64,ramWriteU32,ramWriteU16,peek_write,hp]

theorem fill (a n : Nat) (v : Nat → UInt8) (fit : a+n ≤ 2^64)
    (sep : ∀ p, ¬ P p → p.toNat < a ∨ a+n ≤ p.toNat) :
    Region P (fun r => put r a n v) := by
  refine ⟨fun m => Frame.block m _ _ _ fit sep,?_⟩
  intro m r p hp
  rw [peek_put _ _ _ _ _ fit,peek_put _ _ _ _ _ fit,hp]

theorem zeros (a : Addr) (n : Nat) (sep : Apart (fun p => ¬ P p) a n) :
    Region P (fun r => ramWriteZeros r a n) := by
  simp only [writeZeros_eq]
  exact fill _ _ _ sep.1 sep.2

theorem bytes (a : Addr) (b : ByteArray) (sep : Apart (fun p => ¬ P p) a b.size) :
    Region P (fun r => ramWriteBytes r a b) := by
  simp only [writeBytes_eq]
  exact fill _ _ _ sep.1 sep.2
end Region

variable {l : Loader} {w : InitialWorld} {e : PlatformEnv} {m r : Ram}
variable {a p : Addr} {n : Nat}

def metaArea (p : Addr) := 0x800000 ≤ p.toNat ∧ p.toNat < 0x803000

theorem meta_apart (bounds : 0x800000 ≤ a.toNat ∧ a.toNat+n ≤ 0x803000) :
    Apart (fun p => ¬ metaArea p) a n := by
  refine ⟨by omega,?_⟩
  intro p hp
  unfold metaArea at hp
  omega

theorem file_apart (lo : 0x803000 ≤ a.toNat) (hi : a.toNat+n ≤ 2^64) :
    Apart (fun p => ¬ ¬ metaArea p) a n := by
  refine ⟨hi,?_⟩
  intro p hp
  unfold metaArea at hp
  omega

def params (e : PlatformEnv) (m : Ram) : Ram :=
  ramWriteU64 (put m 0x801000 32 (baByte e.bootSeed)) 0x801020 e.bootEpochSec.toBitVec

def firstPair (w : InitialWorld) (m : Ram) : Ram :=
  ramWriteBytes (ramWriteBytes m 0x900000 w.elfService) 0xb00000 w.elfTools

def coreFile (w : InitialWorld) (m : Ram) : Ram :=
  ramWriteBytes m 0xd00000 w.elfController

def firstRecords (w : InitialWorld) (m : Ram) : Ram :=
  let m := ramWriteU32 m 0x802000 0x900000
  let m := ramWriteU32 m 0x802004 (0x900000+w.elfService.size).toUInt32
  let m := ramWriteU32 m 0x802010 0xb00000
  ramWriteU32 m 0x802014 (0xb00000+w.elfTools.size).toUInt32

def keyRecord (w : InitialWorld) (m : Ram) : Ram :=
  ramWriteU32 (ramWriteZeros m 0x802020 32) 0x802024 (bootSecretKeyLen w).toUInt32

def coreRecord (w : InitialWorld) (m : Ram) : Ram :=
  ramWriteU32 (ramWriteU32 m 0x802030 0xd00000) 0x802034 (0xd00000+w.elfController.size).toUInt32

def header (m : Ram) : Ram :=
  let m := ramWriteU32 m 0x800000 12
  let m := ramWriteU32 m 0x800010 0x801000
  let m := ramWriteU32 m 0x800014 4
  ramWriteU32 m 0x800018 0x802000

def metadata (w : InitialWorld) (e : PlatformEnv) (m : Ram) : Ram :=
  header (coreRecord w (keyRecord w (firstRecords w (params e m))))

theorem params_region (e : PlatformEnv) : Region metaArea (params e) := by
  exact (Region.u64 0x801020 e.bootEpochSec.toBitVec (meta_apart (by decide))).comp
    (Region.fill 0x801000 32 (baByte e.bootSeed) (by decide)
      (fun p hp => by unfold metaArea at hp; omega))

theorem pair_region (hw : valid w) : Region (fun p => ¬ metaArea p) (firstPair w) := by
  have hs := hw.1.serviceElfValid.2.1
  have ht := hw.1.toolsElfValid.2.1
  exact (Region.bytes 0xb00000 w.elfTools
    (file_apart (by decide) (show 0xb00000+w.elfTools.size ≤ 2^64 by omega))).comp
    (Region.bytes 0x900000 w.elfService
      (file_apart (by decide) (show 0x900000+w.elfService.size ≤ 2^64 by omega)))

theorem core_region (hw : valid w) : Region (fun p => ¬ metaArea p) (coreFile w) := by
  have hc := hw.1.controllerElfValid.2.1
  exact Region.bytes 0xd00000 w.elfController
    (file_apart (by decide) (show 0xd00000+w.elfController.size ≤ 2^64 by omega))

theorem workspace_region : Region (fun p => ¬ metaArea p) clearWorkspace :=
  Region.zeros 0x803000 4096 (file_apart (by decide) (by decide))

theorem first_region (w : InitialWorld) : Region metaArea (firstRecords w) :=
  (Region.u32 0x802014 (0xb00000+w.elfTools.size).toUInt32 (meta_apart (by decide))).comp
    ((Region.u32 0x802010 0xb00000 (meta_apart (by decide))).comp
      ((Region.u32 0x802004 (0x900000+w.elfService.size).toUInt32 (meta_apart (by decide))).comp
        (Region.u32 0x802000 0x900000 (meta_apart (by decide)))))

theorem key_region (w : InitialWorld) : Region metaArea (keyRecord w) :=
  (Region.u32 0x802024 (bootSecretKeyLen w).toUInt32 (meta_apart (by decide))).comp
    (Region.zeros 0x802020 32 (meta_apart (by decide)))

theorem coreRecord_region (w : InitialWorld) : Region metaArea (coreRecord w) :=
  (Region.u32 0x802034 (0xd00000+w.elfController.size).toUInt32 (meta_apart (by decide))).comp
    (Region.u32 0x802030 0xd00000 (meta_apart (by decide)))

theorem header_region : Region metaArea header :=
  (Region.u32 0x800018 0x802000 (meta_apart (by decide))).comp
    ((Region.u32 0x800014 4 (meta_apart (by decide))).comp
      ((Region.u32 0x800010 0x801000 (meta_apart (by decide))).comp
        (Region.u32 0x800000 12 (meta_apart (by decide)))))

theorem metadata_region (w : InitialWorld) (e : PlatformEnv) : Region metaArea (metadata w e) :=
  header_region.comp ((coreRecord_region w).comp
    ((key_region w).comp ((first_region w).comp (params_region e))))

def interleaved (w : InitialWorld) (e : PlatformEnv) (r : Ram) : Ram :=
  let r := firstPair w (params e r)
  let r := coreFile w (keyRecord w (firstRecords w r))
  header (clearWorkspace (coreRecord w r))

theorem metadata_eq (hw : valid w) (e : PlatformEnv) (r : Ram) :
    interleaved w e r = metadata w e (clearWorkspace (roleBlock w r)) := by
  unfold interleaved
  dsimp only
  rw [(params_region e).commute (pair_region hw),
    (key_region w).commute (core_region hw),(first_region w).commute (core_region hw),
    (params_region e).commute (core_region hw),(coreRecord_region w).commute workspace_region,
    (key_region w).commute workspace_region,(first_region w).commute workspace_region,
    (params_region e).commute workspace_region]
  rfl

end Kernel.Proofs.Direct.PrepMemory
