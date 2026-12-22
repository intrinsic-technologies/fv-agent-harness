import Kernel.Spec.Guarantees.ProcessView.Files

/-! The caller can be killed or starved before the first user instruction of the child or new
image. -/
set_option autoImplicit false
namespace Kernel.Spec.Guarantees.ProcessView.Images
open X86.Machine Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Statement Kernel.Spec.Elf Kernel.Spec.PageTable

abbrev Args := List (List UInt8)

def word (v : Nat) : List UInt8 := (littleEndianBytes v 8).data.toList

def terminated (xs : Args) : List UInt8 := xs.flatMap (· ++ [0])

def Vector (x : PlatformState) (i : Slot) (v : Nat) (args : Args) : Prop :=
  (v = 0 ∧ args = []) ∨
    (v ≠ 0 ∧ args.length < 32 ∧ BytesAt x i (v+8*args.length) (word 0) ∧
      ∀ j (h : j < args.length), ∃ ptr : Word, ptr ≠ 0 ∧
        BytesAt x i (v+8*j) (word ptr.toNat) ∧
        0 ∉ args[j] ∧ BytesAt x i ptr.toNat (args[j] ++ [0]))

def pointers (base : Nat) (args : Args) : List UInt8 :=
  (List.range args.length).flatMap fun j => word (base + (terminated (args.take j)).length)

/-- The last two zero words are the `AT_NULL` entry. -/
def Stack (x : PlatformState) (i : Slot) (argv envp : Args) : Prop :=
  let av := terminated argv
  let data := av ++ terminated envp
  let base := (0x103ff0000 - data.length) / 16 * 16
  let table := word argv.length ++ pointers base argv ++ word 0 ++
    pointers (base+av.length) envp ++ word 0 ++ word 0 ++ word 0
  let sp := (base - table.length) / 16 * 16
  argv.length + envp.length ≤ 32 ∧ data.length ≤ 4096 ∧
    x.cpu.GPR[4].toNat = sp ∧ BytesAt x i base data ∧ BytesAt x i sp table

def CopiedWindow (x y : PlatformState) (i child : Slot) : Prop :=
  ∀ d < userWindowSize, ∀ b,
    userMappedByte x.cpu.external (USER_VA_BASE + d) b i ↔
      let p := c6iMetalLayout.slotBase child + BitVec.ofNat 64 d
      userByteAddress y.cpu.external child (USER_VA_BASE + d) true p ∧
      PhysicalMemory.read y.cpu.external p = some b

def Child (s : TraceStates) (i child : Slot) (j l : Nat) : Prop :=
  Registers s j l ∧ (s l).cpu.GPR[0] = 0 ∧ FloatingPoint (s j) (s l) ∧
    Cleared (s l) ∧ X86.Helpers.Get_Segment_Base (s l).cpu.FS =
      .ok (ramReadU64 (s j).cpu.external (Transport.proc link i + 736)) ∧
    CopiedWindow (s j) (s l) i child ∧
    ∀ v d, userMappedByte (s l).cpu.external v d child ↔
      userMappedByte (s j).cpu.external v d i

def Replacement (s : TraceStates) (i : Slot) (j l : Nat) : Prop :=
  let x := s j
  let y := s l
  ∃ (u : Files.Inode) (argv envp : Args),
    (∀ path, Files.PathAt x i x.cpu.GPR[7].toNat path → Files.AtPath x.cpu.external path u) ∧
    Files.Can x.cpu.external u (Transport.procField link x i link.procUidOff).toNat 1 ∧
    Vector x i x.cpu.GPR[6].toNat argv ∧ Vector x i x.cpu.GPR[2].toNat envp ∧
    Stack y i argv envp ∧ Cleared y ∧ X86.Helpers.Get_Segment_Base y.cpu.FS = .ok 0 ∧
    let elf := ByteArray.mk (Files.contents x.cpu.external u).toArray
    Fresh y (BitVec.ofNat 64 (elfEntry elf)) y.cpu.GPR[4] ∧ Loaded y.cpu.external i elf

structure History (a : KernelArtifact) (s : TraceStates) (k stop : Nat) : Prop where
  fork : ∀ i j t, k ≤ j → t ≤ stop → Call a s i j → nr s j = 22 →
    Files.Applied s j t → 0 < (s t).cpu.GPR[0].toInt →
    ∃ child : Slot, 3 ≤ child.val ∧ (pid s t child).toNat = (s t).cpu.GPR[0].toNat ∧
      ∀ l, t < l → l ≤ stop → User s l child → Away s child t l →
        pid s l child = pid s t child → Child s i child j l
  exec : ∀ i j l, k ≤ j → l ≤ stop → Call a s i j → nr s j = 23 →
    Next s i j l → (s l).cpu.GPR[0] = 0 → Replacement s i j l

end Kernel.Spec.Guarantees.ProcessView.Images
