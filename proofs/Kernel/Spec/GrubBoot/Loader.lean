import Kernel.Spec.GrubBoot.Pci
import Kernel.Spec.Statement

namespace Kernel.Spec.GrubBoot
open X86 X86.Machine Kernel.Spec.Layout Kernel.Spec.Elf Kernel.Spec.PacketFilter
open Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Statement

structure Loader where
  info    : BitVec 64
  map     : BitVec 64
  cmd     : BitVec 64
  mods    : BitVec 64
  sources : List (BitVec 64)
  command : ByteArray
  entries : List (PhysRange × UInt32)

def Loader.modules (w : InitialWorld) : List ByteArray :=
  w.bootModules

def Loader.spans (l : Loader) (w : InitialWorld) : List PhysRange :=
  [⟨l.info, 52⟩, ⟨l.map, 24 * l.entries.length⟩, ⟨l.cmd, l.command.size + 1⟩,
   ⟨l.mods, 16 * l.sources.length⟩] ++
  l.sources.zipWith (fun a bytes => ⟨a, bytes.size⟩) (Loader.modules w)

def SafeSpan (r : PhysRange) : Prop :=
  let lo := r.base.toNat
  let hi := lo + r.size
  4096 ≤ lo ∧ hi ≤ 0x40000000 ∧
    (hi ≤ 0x9e000 ∨ (0x100000 ≤ lo ∧ hi ≤ 0x200000) ∨
     (KernelLinkMap.pinned.bssEndAddr.toNat ≤ lo ∧ hi ≤ 0x1200000) ∨ 0x21a00000 ≤ lo)

def Backed (ram : Ram) (r : PhysRange) : Prop :=
  ∀ a, r.contains a → (PhysicalMemory.read ram a).isSome

def seedCmdToken (env : PlatformEnv) : ByteArray :=
  let digits := env.bootSeed.data.toList.flatMap fun b =>
    [b.toNat / 16, b.toNat % 16].map fun x => (if x < 10 then 48 + x else 87 + x).toUInt8
  "seed=".toUTF8 ++ ByteArray.mk digits.toArray

/-- GRUB Multiboot1 handoff. -/
structure Loader.Valid (l : Loader) (w : InitialWorld) (env : PlatformEnv) (ram : Ram) : Prop where
  mbiHeader :
    l.info.toNat % 4 = 0 ∧ l.mods.toNat % 4 = 0 ∧
    ramReadU32 ram l.info &&& 0x4c = 0x4c ∧
    (ramReadU32 ram (l.info + 16)).toNat = l.cmd.toNat ∧
    (ramReadU32 ram (l.info + 20)).toNat = (Loader.modules w).length ∧
    (ramReadU32 ram (l.info + 24)).toNat = l.mods.toNat ∧
    (ramReadU32 ram (l.info + 44)).toNat = l.entries.length * 24 ∧
    (ramReadU32 ram (l.info + 48)).toNat = l.map.toNat
  memoryMap :
    l.entries.length * 24 ≤ 4096 ∧
    (∀ i e, l.entries[i]? = some e →
      let p := l.map + BitVec.ofNat 64 (24 * i)
      ramReadU32 ram p = 20 ∧ ramReadU64 ram (p + 4) = e.1.base ∧
      (ramReadU64 ram (p + 12)).toNat = e.1.size ∧ ramReadU32 ram (p + 20) = e.2 ∧
      0 < e.1.size ∧ e.1.base.toNat + e.1.size < 2 ^ 64 ∧
      (e.2 = 1 → ∀ a ∈ apertures, e.1.disjoint a)) ∧
    l.entries.Pairwise (fun a b => a.1.base.toNat + a.1.size ≤ b.1.base.toNat) ∧
    (∀ r ∈ ([⟨0x100000#64, 0x3ff00000⟩, ⟨0x100000000#64, 0x3f00000000⟩] : List PhysRange),
      ∃ e ∈ l.entries, e.2 = 1 ∧ e.1.base.toNat ≤ r.base.toNat ∧
        r.base.toNat + r.size ≤ e.1.base.toNat + e.1.size)
  commandLine :
    SafeSpan ⟨l.cmd, 256⟩ ∧ l.command.size < 256 ∧
    (∃ file clock time : ByteArray,
      (file = ByteArray.empty ∨ file = "/boot/kernel.elf ".toUTF8) ∧
      (clock = ByteArray.empty ∨ clock = "tsc_mhz=2900 ".toUTF8) ∧
      (time = s!"epoch={env.bootEpochSec.toNat} ".toUTF8 ∨
        (env.bootEpochSec = 0 ∧ time = ByteArray.empty)) ∧
      l.command = file ++ clock ++ time ++ seedCmdToken env) ∧
    ramReadBytes ram l.cmd (l.command.size + 1) = l.command.push 0
  modules :
    let ms := Loader.modules w
    l.sources.length = ms.length ∧
    ∀ i bytes, ms[i]? = some bytes →
      let p := l.mods + BitVec.ofNat 64 (16 * i)
      ∃ a, l.sources[i]? = some a ∧ 0x100000 ≤ a.toNat ∧
        (ramReadU32 ram p).toNat = a.toNat ∧
        (ramReadU32 ram (p + 4)).toNat = a.toNat + bytes.size ∧
        ramReadBytes ram a bytes.size = bytes ∧
        (i = 1 ∨ i = 3 → PhysRange.disjoint ⟨0x900000#64, w.elfService.size⟩ ⟨a, bytes.size⟩) ∧
        (i = 3 → PhysRange.disjoint ⟨0xb00000#64, w.elfTools.size⟩ ⟨a, bytes.size⟩) ∧
        PhysRange.disjoint bootScratch ⟨a, bytes.size⟩
  spanLayout :
    (l.spans w).Pairwise PhysRange.disjoint ∧
    (∀ r ∈ l.spans w, SafeSpan r ∧ Backed ram r) ∧
    (∀ r ∈ (l.spans w).take 4, r.base.toNat < 0x100000 →
      ∃ e ∈ l.entries, e.2 = 1 ∧ e.1.base = 0 ∧
        r.base.toNat + (if r.base = l.cmd then 256 else r.size) ≤ e.1.size)

end Kernel.Spec.GrubBoot
