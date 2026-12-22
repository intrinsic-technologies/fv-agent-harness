import Kernel.Spec.Guarantees.Interrupts
import Kernel.Spec.Guarantees.Transport

/-! A user boundary is sampled before signal injection. A slot is a physical allocation; its PID
tells a process from a later child in the same slot. An NMI can interrupt even the instruction that
would enter a call. -/
set_option autoImplicit false
namespace Kernel.Spec.Guarantees.ProcessView
open X86.Machine Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Execution
open Kernel.Spec.World Kernel.Spec.Elf Kernel.Spec.PageTable Kernel.Spec.Statement

abbrev Word := BitVec 64
abbrev Slot := Fin 16
abbrev link := KernelLinkMap.pinned

def User (s : TraceStates) (t : Nat) (i : Slot) : Prop :=
  (s t).cpu.CPL = 3 ∧ Transport.active (s t) i

def pid (s : TraceStates) (t : Nat) (i : Slot) :=
  Transport.procField link (s t) i link.procPidOff

def Away (s : TraceStates) (i : Slot) (k l : Nat) : Prop :=
  ∀ t, k < t → t < l → ¬ User s t i

structure Next (s : TraceStates) (i : Slot) (k l : Nat) : Prop where
  start : User s k i
  order : k < l
  away : Away s i k l
  stop : User s l i
  same : pid s l i = pid s k i

def Call (a : KernelArtifact) (s : TraceStates) (i : Slot) (k : Nat) : Prop :=
  Transport.entered a s k i

def nr (s : TraceStates) (k : Nat) : Nat := (s k).cpu.GPR[0].toNat

def BytesAt (x : PlatformState) (i : Slot) (va : Nat) (data : List UInt8) : Prop :=
  ∀ j (h : j < data.length), userMappedByte x.cpu.external (va+j) data[j] i

def Buffer (x : PlatformState) (i : Slot) (va len : Nat) (p : Word) : Prop :=
  ∃ j < len, userByteAddress x.cpu.external i (va+j) true p

structure Frame (i : Slot) (x y : PlatformState) (out : Word → Prop) : Prop where
  tables : ∀ p, (c6iMetalLayout.slotTables i).contains p →
    PhysicalMemory.read y.cpu.external p = PhysicalMemory.read x.cpu.external p
  mappings : ∀ v w p, userByteAddress x.cpu.external i v w p ↔
    userByteAddress y.cpu.external i v w p
  bytes : ∀ p, (c6iMetalLayout.slotRange i).contains p → ¬ out p →
    PhysicalMemory.read y.cpu.external p = PhysicalMemory.read x.cpu.external p

def Unchanged (i : Slot) (x y : PlatformState) := Frame i x y (fun _ => False)

def image (w : InitialWorld) (i : Slot) : ByteArray :=
  if i.val = 0 then w.elfService else if i.val = 1 then w.elfTools else w.elfController

def covers (h : Elf64Phdr) (v : Nat) : Prop :=
  h.isLoad = true ∧ h.pVaddr ≤ v ∧ v < h.pVaddr + h.pMemsz

def Loaded (m : Ram) (i : Slot) (elf : ByteArray) : Prop :=
  ∀ n < elfPhCount elf, ∀ v, covers (parsePhdr elf n) v →
    (∀ j, n < j → j < elfPhCount elf → ¬ covers (parsePhdr elf j) v) →
    let h := parsePhdr elf n
    let off := v - h.pVaddr
    userMappedByte m v (if off < h.pFilesz then baByte elf (h.pOffset + off) else 0) i

/-- Pages `0x3ef0` to `0x3ff0` are the initial stack interval, which holds the launch page of
slot zero. -/
def Present (elf : ByteArray) (page : Nat) : Prop :=
  (0x3ef0 ≤ page ∧ page < 0x3ff0) ∨
    ∃ n < elfPhCount elf, ∃ v, covers (parsePhdr elf n) v ∧
      (v - USER_VA_BASE) / 4096 = page

def TableWord (m : Ram) (p value : Word) : Prop :=
  ramReadU64 m p = value ∧ ∀ j : Nat, j < 8 →
    (PhysicalMemory.read m (p + BitVec.ofNat 64 j)).isSome

structure InitialWindow (m : Ram) (i : Slot) (elf : ByteArray) : Prop where
  pml : TableWord m (c6iMetalLayout.slotPml4 i) (c6iMetalLayout.slotPml4 i + 0x1027)
  pdpt : TableWord m (c6iMetalLayout.slotPml4 i + 0x1020) (c6iMetalLayout.slotPml4 i + 0x2027)
  pd : ∀ j < 32, TableWord m (c6iMetalLayout.slotPml4 i + BitVec.ofNat 64 (0x2000+8*j))
    (c6iMetalLayout.slotPml4 i + BitVec.ofNat 64 (0x3027+4096*j))
  pt : ∀ j < 16384, let p := c6iMetalLayout.slotPml4 i + BitVec.ofNat 64 (0x3000+8*j)
    (Present elf j → TableWord m p (c6iMetalLayout.slotBase i + BitVec.ofNat 64 (4096*j+0x67))) ∧
    (¬ Present elf j → TableWord m p 0)
  resident : ∀ j < 2^26, Present elf (j/4096) →
    let p := c6iMetalLayout.slotBase i + BitVec.ofNat 64 j
    userByteAddress m i (USER_VA_BASE+j) true p ∧ (PhysicalMemory.read m p).isSome

def FirstVisit (s : TraceStates) (i : Slot) (t : Nat) : Prop :=
  User s t i ∧ ∀ j < t, ¬ User s j i

structure Fresh (x : PlatformState) (ip sp : Word) : Prop where
  rip : x.cpu.RIP = ip
  /-- IRET keeps the reserved bits of the outgoing kernel flags. -/
  flags : x.cpu.RFLAGS &&& 0x3f7fd5 = 0
  gpr : ∀ j : Nat, (hj : j < 16) →
    x.cpu.GPR[j]'(by omega) = if j = 4 then sp else 0

structure Launch (w : InitialWorld) (s : TraceStates) (k stop : Nat) : Prop where
  first : User s k 0
  topology : Transport.initialTopology link s k
  unused : ∀ i : Slot, 3 ≤ i.val → Transport.procField link (s k) i link.procNetCapOff = 0
  window : ∀ i : Slot, i.val < 3 → InitialWindow (s k).cpu.external i (image w i)
  loaded : ∀ i : Slot, i.val < 3 → Loaded (s k).cpu.external i (image w i)
  initial : ∀ i : Slot, i.val < 3 → ∀ t ≤ stop, FirstVisit s i t →
    Fresh (s t) (BitVec.ofNat 64 (elfEntry (image w i))) 0x103feffc0 ∧
    Unchanged i (s k) (s t)

def UserStep (e : PlatformEnv) (sig : SignalSchedule) (s : TraceStates)
    (i : Slot) (k : Nat) : Prop :=
  let b := raiseSignal (sig k) (s k)
  letI : Bindings := mkStepBindings e.staticBindings b.tsc
  ∃ cpu, cpuStep e b = (some (.next cpu), []) ∧
    {cpu with external := (s (k+1)).cpu.external} = (s (k+1)).cpu ∧
    ∀ p, (c6iMetalLayout.slotRange i).contains p →
      PhysicalMemory.read (s (k+1)).cpu.external p = PhysicalMemory.read cpu.external p

/-- R11 after the hardware fetch and the return stub in trap.S. -/
def savedFlags (f : Word) : Word :=
  (X86.Runtime.setSlice f 16 1 0 &&& 0xffffffffffff8cff) ||| 2

def returnFlags (f : Word) : Word := (f &&& 0x3c7fd7) ||| 2

/-- The legacy FXSAVE64 format. FXRSTOR rebuilds the full x87 tags from the saved occupancy bits
and the values, and normalizes status and reserved bits. -/
-- CR4 = 0x620 and XCR0 = 1 leave vector state above XMM inaccessible on covered user steps.
structure FloatingPoint (x y : PlatformState) : Prop where
  xmm : ∀ g : Fin 16, (y.cpu.ZMM[g.val]'(by omega)).extractLsb' 0 128 =
    (x.cpu.ZMM[g.val]'(by omega)).extractLsb' 0 128
  mxcsr : y.cpu.MXCSR = x.cpu.MXCSR
  stack : y.cpu.FP87 = x.cpu.FP87
  control : y.cpu.FP87_Control &&& 0x1f3f = x.cpu.FP87_Control &&& 0x1f3f
  status : y.cpu.FP87_Status &&& 0x7f7f = x.cpu.FP87_Status &&& 0x7f7f
  opcode : y.cpu.FP87_FOP = x.cpu.FP87_FOP
  pointer : y.cpu.FP87_FIP.extractLsb' 0 48 = x.cpu.FP87_FIP.extractLsb' 0 48
  data : y.cpu.FP87_FDP = x.cpu.FP87_FDP
  occupied : ∀ g : Fin 8, (y.cpu.FP87_Tag_Word.extractLsb' (2*g.val) 2 = 3 ↔
    x.cpu.FP87_Tag_Word.extractLsb' (2*g.val) 2 = 3)

/-- A temporary change of CR3 for kernel work does not select a new process. The scheduler
records a selection in the current-slot word. -/
def Switched (s : TraceStates) (i : Slot) (j l : Nat) : Prop :=
  ∃ t, j < t ∧ t < l ∧ ramReadU32 (s t).cpu.external link.currentSlotAddr ≠ i.val.toUInt32

def Cleared (y : PlatformState) : Prop :=
  y.cpu.DS.selector = 0 ∧ y.cpu.ES.selector = 0 ∧
  y.cpu.FS.selector = 0 ∧ y.cpu.GS.selector = 0 ∧
  X86.Helpers.Get_Segment_Base y.cpu.GS = .ok 0

/-- Call 21 with `0x1002` is `ARCH_SET_FS`. -/
def Bases (s : TraceStates) (i : Slot) (j l : Nat) : Prop :=
  let x := (s j).cpu
  let y := (s l).cpu
  let set := x.GPR[0] = 21 ∧ x.GPR[7] = 0x1002 ∧ x.GPR[6].toNat < 2^47
  let fs := ramReadU64 x.external (Transport.proc link i + 736)
  let get := X86.Helpers.Get_Segment_Base
  y.CS.selector = 0x2b ∧ y.SS.selector = 0x23 ∧
    ((Switched s i j l ∧ Cleared (s l) ∧ get y.FS = .ok (if set then x.GPR[6] else fs)) ∨
    (¬ Switched s i j l ∧ y.DS.selector = x.DS.selector ∧ y.ES.selector = x.ES.selector ∧
      y.FS.selector = x.FS.selector ∧ y.GS.selector = x.GS.selector ∧ get y.GS = get x.GS ∧
      get y.FS = if set then .ok x.GPR[6] else get x.FS))

/-- RCX at LSTAR already includes the decoded instruction length. -/
structure Registers (s : TraceStates) (k l : Nat) : Prop where
  ip : (s l).cpu.RIP = (s (k+1)).cpu.GPR[1]
  flags : (s l).cpu.RFLAGS = returnFlags (savedFlags (s k).cpu.RFLAGS)
  gpr : ∀ j : Nat, (hj : j < 16) → j ≠ 0 →
    (s l).cpu.GPR[j]'(by omega) =
      if j = 1 then (s (k+1)).cpu.GPR[1]
      else if j = 11 then savedFlags (s k).cpu.RFLAGS
      else (s k).cpu.GPR[j]'(by omega)

/-- The array of iovecs is sampled before any output is copied. -/
def VectorOutput (x : PlatformState) (i : Slot) (p : Word) : Prop :=
  ∃ j < min x.cpu.GPR[2].toNat 16, ∃ ptr len : Word,
    BytesAt x i (x.cpu.GPR[6].toNat + 16*j)
      ((littleEndianBytes ptr.toNat 8).data.toList ++ (littleEndianBytes len.toNat 8).data.toList) ∧
    Buffer x i ptr.toNat (min len.toNat 4096) p

def output (x : PlatformState) (i : Slot) (p : Word) : Prop :=
  let a := x.cpu.GPR[7].toNat
  let b := x.cpu.GPR[6].toNat
  let c := x.cpu.GPR[2].toNat
  match x.cpu.GPR[0].toNat with
  | 0 | 11 => Buffer x i b (min c 4096) p
  | 2 => VectorOutput x i p
  | 7 | 8 | 9 => Buffer x i b 32 p
  | 17 | 35 => Buffer x i a b p
  | 24 => Buffer x i b 4 p
  | 27 => Buffer x i a 8 p
  | 30 => Buffer x i a (8 * min b 32) p
  | 32 => Buffer x i b 16 p
  | 33 => Buffer x i a (min b 4096) p
  | 36 => i = 0 ∧ Buffer x i a 1024 p
  | _ => False

def PageExtent (addr len v : Nat) : Prop :=
  let bytes := if addr < 2^33 then 4096 else 2097152
  addr ≤ v ∧ v < addr + (len + (bytes-1)) / bytes * bytes

def VmResume (s : TraceStates) (i : Slot) (k l : Nat) : Prop :=
  let a := (s k).cpu.GPR[7].toNat
  let len := (s k).cpu.GPR[6].toNat
  let r := (s l).cpu.GPR[0].toNat
  let change := fun v =>
    match nr s k with
    | 18 => USER_VA_BASE ≤ v ∧ v < 0x102000000
    | 19 => PageExtent r len v
    | 20 => PageExtent a len v
    | _ => False
  (∀ v w p, ¬ change v → (userByteAddress (s k).cpu.external i v w p ↔
    userByteAddress (s l).cpu.external i v w p)) ∧
  ∀ p, (c6iMetalLayout.slotRange i).contains p →
    PhysicalMemory.read (s l).cpu.external p ≠ PhysicalMemory.read (s k).cpu.external p →
    nr s k ≠ 20 ∧ PhysicalMemory.read (s l).cpu.external p = some 0 ∧
    ∃ v, change v ∧ userByteAddress (s l).cpu.external i v true p

/-- Calls 18, 19 and 20 are brk, mmap and munmap; 23 is execve. -/
def CallResume (s : TraceStates) (i : Slot) (k l : Nat) : Prop :=
  (Registers s k l ∧ FloatingPoint (s k) (s l) ∧ Bases s i k l ∧
    if nr s k ∈ [18,19,20] then VmResume s i k l
    else Frame i (s k) (s l) (output (s k) i)) ∨
  (nr s k = 23 ∧ Fresh (s l) (s l).cpu.RIP (s l).cpu.GPR[4] ∧
    ∃ t, k < t ∧ t < l ∧ (s t).cpu.RIP = link.execCloexecPc ∧
      (s t).cpu.GPR[7] = Transport.proc link i)

def Resume (a : KernelArtifact) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Slot) (k l : Nat) : Prop :=
  let s := traceWith e sig b
  l = k+1 ∨
  (NmiDeliveredAt e sig b k ∧ l = k+2 ∧ ResumesAs (s k).cpu (s l).cpu ∧
    (s l).cpu.RFLAGS = expectedNmiSavedRflags (s k).cpu ∧ Unchanged i (s k) (s l)) ∨
  (Call a s i k ∧ CallResume s i k l)

end Kernel.Spec.Guarantees.ProcessView
