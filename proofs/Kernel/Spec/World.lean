import Kernel.Spec.Layout
import Kernel.Spec.Elf
import Kernel.Spec.PacketFilter
import Kernel.Spec.Platform

namespace Kernel.Spec.World

open X86 X86.Machine Kernel.Spec.Layout Kernel.Spec.Elf Kernel.Spec.PacketFilter Kernel.Spec.Platform

/-- No wraparound: `-ENOSPC` at `UINT64_MAX`. -/
abbrev InodeId := UInt64

def uidTools : UInt32 := 2

def roundUpPage (size : Nat) : Nat :=
  ((size + 4095) / 4096) * 4096

structure InodeMeta where
  id       : InodeId
  path     : String
  isDir    : Bool
  ownerUid : UInt32
  mode     : UInt32      -- POSIX permission bits
  size     : Nat
  physBase : BitVec 64
  deriving DecidableEq, Repr

/-- The tree created by `ramfs_init` in `kernel/src/ramfs.c`. -/
def bootRamfsInodes (L : LayoutConfig) (keySize : Nat) : List InodeMeta :=
  [ { id := 1, path := "/",                isDir := true,  ownerUid := 0, mode := 0o755, size := 0,       physBase := L.ramfsPool.base },
    { id := 2, path := "/secret",          isDir := true,  ownerUid := 0, mode := 0o755, size := 0,       physBase := L.ramfsPool.base },
    { id := 3, path := "/secret/api_token", isDir := false, ownerUid := 0, mode := 0o400, size := keySize, physBase := L.ramfsPool.base },
    { id := 4, path := "/work",            isDir := true,  ownerUid := 2, mode := 0o755, size := 0,       physBase := L.ramfsPool.base } ]

def InodeMeta.payloadRange (m : InodeMeta) : PhysRange :=
  ⟨m.physBase, m.size⟩

def InodeMeta.allocRange (m : InodeMeta) : PhysRange :=
  ⟨m.physBase, roundUpPage m.size⟩

def ValidNicMmioBase (base : BitVec 64) : Prop :=
  base.toNat % enaBarSize = 0 ∧
  enaBarLo ≤ base.toNat ∧ base.toNat + enaBarSize ≤ enaBarEnd

instance (base : BitVec 64) : Decidable (ValidNicMmioBase base) := by
  unfold ValidNicMmioBase
  infer_instance

def effectiveFilter (cfg : FilterConfig) (deviceMac : MacAddr) : FilterConfig :=
  { cfg with nicMac := deviceMac }

/-- Firmware and GRUB leave some value in these registers and the boot code never writes them.
Every statement holds for all values; the zero defaults are only for building examples.
- `zmm`, `k`: `fxrstor64` zeroes bits 0–127 of vector registers 0–15. The kernel never sets
  `CR4.OSXSAVE`, so no instruction can reach the other bits, registers 16–31, or the mask registers.
- `cr2`: changed only by a page fault.
- `dr0`–`dr3`: inactive because the boot code disables all breakpoints (`DR7`), and unreadable
  from ring 3 (`CR4.DE = 0`).
- `kernelGsBase`: only `SWAPGS`, a ring-0 instruction the kernel does not use, reads it.
- `tpr`: only matters for maskable interrupts, which stay disabled. -/
structure InheritedCpu where
  zmm          : X86.Runtime.Array 32 (BitVec 512) := Vector.replicate 32 0
  k            : X86.Runtime.Array 8 (BitVec 64) := Vector.replicate 8 0
  cr2          : BitVec 64 := 0
  dr0          : BitVec 64 := 0
  dr1          : BitVec 64 := 0
  dr2          : BitVec 64 := 0
  dr3          : BitVec 64 := 0
  kernelGsBase : BitVec 64 := 0
  tpr          : BitVec 8 := 0

structure BootHandoff where
  byte             : BitVec 64 → UInt8 := fun _ => 0
  interruptPending : Bool := false
  vector           : Fin 256 := 0
  cpu              : InheritedCpu := {}

def retainedByte (p : BitVec 64) : Bool :=
  let a := p.toNat
  (0x20bd97 ≤ a && a < 0x20c000) ||                -- padding after .text (phdr[0] ends at 0x20bd97)
  (0x20c578 ≤ a && a < 0x20d000) ||                -- padding after .rodata (phdr[1] ends at 0x20c578)
  (0x1200040 ≤ a && a < 0x1201000) ||              -- after GDT
  (0x1204069 ≤ a && a < 0x1220000) ||              -- after TSS/IOPB, before RSP0 stack (includes IST2 frame)
  (0x1240000 ≤ a && a < 0x1a00000) ||              -- remaining boot memory and ENA DMA window
  (0x1a09000 ≤ a && a < 0x21a00000) ||             -- PT pool after 9-page K_PT_ZERO_BYTES clear
  (0x100000000 ≤ a && a < 0x4000000000)            -- ramfs file pool (4..47 GiB) and user slots 0..15 (47..256 GiB)

/-- `elfService`, `elfTools` and `elfController` are untrusted ring-3 static ELF64 images loaded
into slots 0, 1 and 2. -/
structure InitialWorld where
  layout        : LayoutConfig
  netCfg        : FilterConfig
  nicMmioBase   : BitVec 64 := BitVec.ofNat 64 enaBarLo
  elfService    : ByteArray
  elfTools      : ByteArray
  inodes        : List InodeMeta
  payload       : InodeId → ByteArray
  /-- Raw MAC reported by ENA; the kernel must reject invalid values. -/
  deviceMac     : MacAddr := netCfg.nicMac
  elfController : ByteArray := ByteArray.empty
  handoff       : BootHandoff := {}

def InitialWorld.bootHandoff (w : InitialWorld) : BootHandoff :=
  { w.handoff with byte := fun p => if retainedByte p then w.handoff.byte p else 0 }

def InitialWorld.bootModules (w : InitialWorld) : List ByteArray :=
  [w.elfService, w.elfTools, w.payload 3, w.elfController]

def InitialWorld.findInode (w : InitialWorld) (id : InodeId) : Option InodeMeta :=
  w.inodes.find? (fun m => m.id == id)

def InitialWorld.inPayload (w : InitialWorld) (id : InodeId) (pa : BitVec 64) : Prop :=
  ∃ m, w.findInode id = some m ∧ m.isDir = false ∧ m.payloadRange.contains pa

structure InitialWorld.Valid (w : InitialWorld) : Prop where
  layoutValid         : w.layout.Valid
  layoutIsC6iMetal    : w.layout = c6iMetalLayout
  nicMmioBaseValid    : ValidNicMmioBase w.nicMmioBase
  serviceElfValid     : ValidUserElf w.elfService
  toolsElfValid       : ValidUserElf w.elfTools
  controllerElfValid  : ValidUserElf w.elfController
  inodeIdsNodup       : (w.inodes.map (·.id)).Nodup
  inodePathsNodup     : (w.inodes.map (·.path)).Nodup
  dirsEmpty           : ∀ m ∈ w.inodes, m.isDir = true → m.size = 0 ∧ (w.payload m.id).size = 0
  regularFilesValid   : ∀ m ∈ w.inodes, m.isDir = false →
    m.size ≤ 0x800000 ∧
    m.physBase.toNat % 4096 = 0 ∧
    w.layout.ramfsPool.base.toNat ≤ m.physBase.toNat ∧
    m.physBase.toNat + roundUpPage m.size ≤ w.layout.ramfsPool.base.toNat + w.layout.ramfsPool.size ∧
    (w.payload m.id).size = m.size
  regularFilesDisjoint : ∀ m₁ ∈ w.inodes, ∀ m₂ ∈ w.inodes, m₁.id ≠ m₂.id →
    m₁.isDir = false → m₂.isDir = false →
    PhysRange.disjoint m₁.allocRange m₂.allocRange

def InitialWorld.ValidFor (L : LayoutConfig) (cfg : FilterConfig) (w : InitialWorld) : Prop :=
  w.Valid ∧
  w.layout = L ∧
  w.netCfg = effectiveFilter cfg w.deviceMac ∧
  ∃ keySize, keySize ≤ 0x800000 ∧ w.inodes = bootRamfsInodes L keySize

def SameShape (w₁ w₂ : InitialWorld) : Prop :=
  w₁.layout = w₂.layout ∧
  w₁.netCfg = w₂.netCfg ∧
  w₁.nicMmioBase = w₂.nicMmioBase ∧
  w₁.elfService = w₂.elfService ∧
  w₁.elfTools = w₂.elfTools ∧
  w₁.elfController = w₂.elfController ∧
  w₁.deviceMac = w₂.deviceMac ∧
  w₁.bootHandoff = w₂.bootHandoff ∧
  w₁.inodes = w₂.inodes ∧
  (∀ m ∈ w₁.inodes, m.isDir = false →
    (w₁.payload m.id).size = m.size ∧ (w₂.payload m.id).size = m.size)

def ProtectedFile (w : InitialWorld) (id : InodeId) : Prop :=
  ∃ m, w.findInode id = some m ∧
    m.isDir = false ∧
    m.ownerUid ≠ uidTools ∧
    (m.mode &&& 0o007) = 0

theorem hostKey_is_protected {L : LayoutConfig} {cfg : FilterConfig} {w : InitialWorld}
    (hw : w.ValidFor L cfg) : ProtectedFile w 3 := by
  obtain ⟨_, _, _, keySize, _, hinodes⟩ := hw
  refine ⟨{ id := 3, path := "/secret/api_token", isDir := false,
            ownerUid := 0, mode := 0o400, size := keySize, physBase := L.ramfsPool.base }, ?_,
          rfl, ?_, ?_⟩
  · simp [InitialWorld.findInode, hinodes, bootRamfsInodes]
  · simp [uidTools]
  · change (0o400 : UInt32) &&& 0o007 = 0; decide

def SameBacking (r₁ r₂ : Ram) : Prop :=
  ∀ pa : BitVec 64, (PhysicalMemory.read r₁ pa).isSome ↔ (PhysicalMemory.read r₂ pa).isSome

def AgreeOn (S : BitVec 64 → Prop) (r₁ r₂ : Ram) : Prop :=
  ∀ pa : BitVec 64, S pa → PhysicalMemory.read r₁ pa = PhysicalMemory.read r₂ pa

def AgreeOutside (S : BitVec 64 → Prop) (r₁ r₂ : Ram) : Prop :=
  ∀ pa : BitVec 64, ¬ S pa → PhysicalMemory.read r₁ pa = PhysicalMemory.read r₂ pa

def StatesAgreeOutside (S : BitVec 64 → Prop) (b₁ b₂ : PlatformState) : Prop :=
  b₁.nic = b₂.nic ∧
  b₁.stepNum = b₂.stepNum ∧
  b₁.tsc = b₂.tsc ∧
  b₁.rxCursor = b₂.rxCursor ∧
  { b₁.cpu with external := b₂.cpu.external } = b₂.cpu ∧
  AgreeOutside S b₁.cpu.external b₂.cpu.external

def StepResultAgreesOutside (S : BitVec 64 → Prop) :
    PlatformStepResult → PlatformStepResult → Prop
  | .next b₁ obs₁, .next b₂ obs₂ => obs₁ = obs₂ ∧ StatesAgreeOutside S b₁ b₂
  | .halted b₁, .halted b₂       => StatesAgreeOutside S b₁ b₂
  | .failed r₁ b₁, .failed r₂ b₂ => r₁ = r₂ ∧ StatesAgreeOutside S b₁ b₂
  | _, _                         => False

def stepResultRam : PlatformStepResult → Ram
  | .next b _   => b.cpu.external
  | .halted b   => b.cpu.external
  | .failed _ b => b.cpu.external

end Kernel.Spec.World
