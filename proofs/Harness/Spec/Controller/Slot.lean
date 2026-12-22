import Harness.Spec.Images.Controller
import Kernel.Spec.Machine.Model
import Kernel.Spec.Machine.Virtual
import Harness.Spec.Agent.Service
import Harness.Spec.Controller.Outbox
import Harness.Spec.Controller.PipeEvent
import X86.UserProcess.Profile

variable [deployment : Harness.Spec.Deployment]
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Harness.Spec.Controller

open X86 X86.Machine X86.Helpers X86.UserProcess
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Elf
open Kernel.Spec.Machine
open JobChannel
open JobChannel.Startup
open JobChannel.HTTPS (Authenticated ProviderLog)
open JobChannel.HTTPS.Agent (KernelRun Session Boundary Integrity)
open JobChannel.HTTPS.Agent.Pipes (Tape Transfer Preserves record slot sent written read)
open scoped JobChannel.Startup.Virtual

/-- Mapped pages of slot 2: RX text, prompt page, 838 BSS pages, and 1 MiB stack below top. -/
def slot2Pages (i : Nat) : Bool :=
  decide (i < 0x348 ∨ (0x3ef0 ≤ i ∧ i < 0x3ff0))

omit deployment in
theorem coreFits : Window.Fits c6iMetalLayout 2 := by decide

def coreHome : Window.Home := Window.home coreFits

abbrev CoreCPU := Virtual.Cpu coreHome slot2Pages

/-- `Startup.entry` is `0x100000000`. -/
def pcAt (n : Nat) : BitVec 64 := Startup.entry + BitVec.ofNat 64 n

/-- Offset of the 124-byte transfer routine in the controller ELF text segment. -/
def transferOffset : Nat := 0xb00

def transferPc (i : Nat) : BitVec 64 := pcAt transferOffset + BitVec.ofNat 64 i

def bump (a : BitVec 64) (n : Nat) : BitVec 64 := a + BitVec.ofNat 64 n

/-- Offset of the `SYSCALL` instruction inside the transfer routine. -/
def sysOff (p : Harness.Pipe) : Nat := if p.writes then 0x6d else 0x22

def Resident {σ : Type} [PhysicalMemory σ] (m : σ) (a : BitVec 64) (b : Bytes) : Prop :=
  ∀ i (h : i < b.length), PhysicalMemory.read m (bump a i) = some b[i]

/-- Event delivered at a controller `SYSCALL` boundary. -/
inductive Signal where
  | park
  | reply (v : BitVec 64)
  deriving DecidableEq, Repr

/-- Size of the controller's read-only data segment. -/
def roSize : JobChannel.Controller.Edition → Nat
  | .compact _ => 0xbb1
  | .extended _ => 0xda1

def initialAddr : BitVec 64 := 0x100001000
def seenAddr : BitVec 64 := 0x100002000
def stackPage : BitVec 64 := 0x103fef000
def bootSP : BitVec 64 := 0x103ff0000 - 16 - 48

def slotRegs : Vector (BitVec 64) 16 :=
  #v[0,0,0,0,bootSP,0,0,0,0,0,0,0,0,0,0,0]

def program (img : ByteArray) : Bytes :=
  List.ofFn fun i : Fin (Startup.fileSize img) => baByte img (Startup.offset img + i.val)

def constants (img : ByteArray) (ed : JobChannel.Controller.Edition) : Bytes :=
  List.ofFn fun i : Fin (roSize ed) => baByte img (0x2000 + i.val)

def blank : Bytes := List.replicate 0x3450a0 (0 : UInt8)

/-- `argv[0] = "core"` and the argument vector, in the final 64 bytes of the boot stack page. -/
def args : Bytes :=
  [1,0,0,0,0,0,0,0, 0xf0,0xff,0xfe,3,1,0,0,0] ++
  List.replicate 32 (0 : UInt8) ++ [99,111,114,101,0] ++ List.replicate 11 (0 : UInt8)

def pageData : Bytes := List.replicate 4032 (0 : UInt8) ++ args

def fillWords (addr val : Nat → BitVec 64) (n : Nat) (ram : Ram) : Ram :=
  Nat.fold n (fun i _ acc => ramWriteU64 acc (addr i) (val i)) ram

abbrev tableSlots : Nat := 35 * 512

def entrySite (a : Window.Home) (i : Nat) : BitVec 64 :=
  RingThree.word a.root (i * 8)

def entryContent (a : Window.Home) (live : Window.Present) (i : Nat) : BitVec 64 :=
  if i = 0 then RingThree.word (a.root + 1) 0x27
  else if i = 516 then RingThree.word (a.root + 2) 0x27
  else if 1024 ≤ i ∧ i < 1056 then RingThree.word (a.root + 3 + (i - 1024)) 0x27
  else if 1536 ≤ i ∧ live (i - 1536) then RingThree.word (a.data + (i - 1536)) 0x67
  else 0

def installTables (a : Window.Home) (live : Window.Present) (m : Ram) : Ram :=
  fillWords (entrySite a) (entryContent a live) tableSlots m

def cells (p : Address) (n : Nat) : List Address :=
  (List.range n).map fun i => p + BitVec.ofNat 64 i

def scatter (m : Ram) : List Address → Bytes → Ram
  | x :: xs, c :: cs => scatter (m.insert x c) xs cs
  | _, _ => m

def place (a : Window.Home) (m : Ram) (v : Address) (b : Bytes) : Ram :=
  scatter m (cells (Window.base a v.toNat) b.length) b

def prepared (a : Window.Home) (img : ByteArray) (ed : JobChannel.Controller.Edition)
    (seed : Ram) : Ram :=
  place a (place a (place a (place a seed Startup.entry (program img))
    initialAddr (constants img ed)) seenAddr blank) stackPage pageData

def virtualInitial (a : Window.Home) (live : Window.Present) (m : Ram)
    (regs : Vector Address 16) (ip : Address) : Virtual.Cpu a live :=
  Profile.initialState .user (fun _ => false) (Window.virtual a live (installTables a live m))
    regs ip default (Window.view a live).cr3 0

def coreSeed (r : KernelRun) (k : Nat) : Ram := (r.state k).cpu.external

def coreStart (r : KernelRun) (k : Nat) (ed : JobChannel.Controller.Edition) : CoreCPU :=
  virtualInitial coreHome slot2Pages
    (prepared coreHome r.world.elfController ed (coreSeed r k)) slotRegs Startup.entry

def EntryAt (ram : Ram) (addr value : BitVec 64) : Prop :=
  ∃ bytes : Nat → UInt8, (∀ i < 8, ram[addr + BitVec.ofNat 64 i]? = some (bytes i)) ∧
    assembleBytes 64 8 bytes = value

structure WindowImage (a : Window.Home) (live : Window.Present) (ram : Ram) : Prop where
  pml : EntryAt ram (RingThree.word a.root 0) (RingThree.word (a.root + 1) 0x27)
  pdpt : EntryAt ram (RingThree.word (a.root + 1) 32) (RingThree.word (a.root + 2) 0x27)
  pd : ∀ k < 32, EntryAt ram (RingThree.word (a.root + 2) (k * 8))
    (RingThree.word (a.root + 3 + k) 0x27)
  pt : ∀ j < Window.pages, live j = true →
    EntryAt ram (RingThree.word (a.root + 3) (j * 8)) (RingThree.word (a.data + j) 0x67)

structure WindowSparse (a : Window.Home) (live : Window.Present) (ram : Ram) : Prop
    extends WindowImage a live ram where
  hole : ∀ j < Window.pages, live j = false →
    EntryAt ram (RingThree.word (a.root + 3) (j * 8)) 0

def Usable {a : Window.Home} {live : Window.Present} (m : Virtual.Slot a live)
    (v : Address) (n : Nat) : Prop :=
  Window.Span live v.toNat n ∧ ∀ i < n, (PhysicalMemory.read m (v + BitVec.ofNat 64 i)).isSome

structure SlotChange {a : Window.Home} {live : Window.Present}
    (s t : Virtual.Cpu a live) (lo hi : Nat) : Prop where
  rights : ∀ {v n}, Usable s.external v n → Usable t.external v n
  other : ∀ x : BitVec 64, x.toNat < lo ∨ hi ≤ x.toNat →
    PhysicalMemory.read t.external x = PhysicalMemory.read s.external x

def SlotCodeIn {a : Window.Home} {live : Window.Present}
    (code : CodeMap) (s : Virtual.Cpu a live) : Prop :=
  ∀ x ∈ code, x.1.toNat < Virtual.ceiling ∧ PhysicalMemory.read s.external x.1 = some x.2

/-- Controller code outside the transfer function and CRT exit. -/
def internalPc (ip : Nat) : Prop :=
  (0x100000020 ≤ ip ∧ ip < 0x100000b00) ∨ (0x100000b80 ≤ ip ∧ ip < 0x100000c54)

instance (ip : Nat) : Decidable (internalPc ip) := by
  unfold internalPc
  infer_instance

structure Ports where
  request : Harness.Traffic.Channel
  reply : Harness.Traffic.Channel
  command : Harness.Traffic.Channel
  result : Harness.Traffic.Channel
  schedule : List Signal

def produced (ch : Harness.Traffic.Channel) : Bytes :=
  ch.received ++ ch.ring.queue.data

def portsOutput (p : Ports) : Harness.Pipe → Bytes
  | .request => produced p.request
  | .reply => p.reply.received
  | .command => produced p.command
  | .result => p.result.received

def pipeDelta (r : KernelRun) (k n : Nat) (d : Harness.Pipe) : Bytes :=
  if d.writes then written r k n d else read r k n d

def pipeInterval (r : KernelRun) (k i j : Nat) (d : Harness.Pipe) : Bytes :=
  (List.range' i (j - i)).flatMap fun t => pipeDelta r k t d

def Matches (r : KernelRun) (k i j : Nat) (p q : Ports) : Prop :=
  i ≤ j ∧ ∀ d, portsOutput q d = portsOutput p d ++ pipeInterval r k i j d

section BindingsParam

variable [b : Bindings]

abbrev physicalBits : Nat := b.processor.config.Max_Physical_Address.toNat

structure RingThreeControls (a : AddressSpace) (s : RamState) : Prop where
  cpu : CpuReady s
  running : Prelude.ExecutionReady s
  decoder : DecoderFeatures s
  user : s.CPL = 3
  root : s.CR3 = a.cr3
  cr0 : Prelude.SupportedIntegerCR0 s.CR0
  cr4 : Prelude.SupportedIntegerCR4 s.CR4
  pks : s.CR4.PKS = 0
  lme : s.IA32_EFER.LME = 1
  maxPA : 32 ≤ b.processor.config.Max_Physical_Address ∧
    b.processor.config.Max_Physical_Address ≤ 52
  smrr : Prelude.SMRRUnblocked b s

structure WindowReady (a : Window.Home) (live : Window.Present) (s : RamState) : Prop where
  image : WindowImage a live s.external
  cap : (a.data + Window.pages) * 4096 ≤ 2 ^ physicalBits
  ctl : RingThreeControls (Window.view a live) s
  wb : Window.WriteBack a live s

structure FetchConditions (a : AddressSpace) (s : RamState) : Prop where
  codeFlag : s.CS.is_code.isSome
  dataFlag : s.CS.is_64bit_mode_data_segment.isSome
  lam : Prelude.ReportsCPUFeature b.processor s CPUID_LAM_Encoding false
  lass : Prelude.ReportsCPUFeature b.processor s CPUID_LASS_Encoding false
  typed : ∀ va pa, a.vaToPa va = some pa → ∀ pat,
    ∃ mt, (Get_Memory_Type pa pat).run s = (.ok mt, s)

structure SlotOk {a : Window.Home} {live : Window.Present} (s : Virtual.Cpu a live) : Prop where
  window : WindowReady a live (hardware s)
  fetchOk : FetchConditions (Window.view a live) (hardware s)
  lam : Prelude.ReportsCPUFeature b.processor s CPUID_LAM_Encoding false
  lass : Prelude.ReportsCPUFeature b.processor s CPUID_LASS_Encoding false
  segments : ∀ x : Bool, (if x then s.SS else s.DS).is_code.isSome ∧
    (if x then s.SS else s.DS).is_64bit_mode_data_segment.isSome
  stack : s.SS.is_stack = some true
  rpl : X86.Runtime.Unsigned (Segment_Selector.RPL s.CS.selector) = 3
  holes : WindowSparse a live s.external.ram

structure SlotReadyToStep {a : Window.Home} {live : Window.Present}
    (s : Virtual.Cpu a live) : Prop where
  cpu : CpuReady s
  ready : Prelude.ExecutionReady s
  features : DecoderFeatures s
  model : SlotOk s

end BindingsParam

def slotSeed : RamState :=
  Profile.initialState .user (fun _ => false) Ram.empty (Vector.replicate 16 0) 0 default 0 0

def slotQuery : Cpuid.Query := fun _ _ leaf _ => .ok <| match leaf with
  | 0 => (7, 0, 0, 0)
  | 1 => (0, 0, 0, 0x19000)
  | 0x80000000 => (0x80000008, 0, 0, 0)
  | 0x80000008 => (0x3034, 0, 0, 0)
  | _ => (0, 0, 0, 0)

@[instance_reducible] def slotProcessor : Processor :=
  ((Processor.initialize slotQuery slotSeed .Core 64).toOption.get (by decide +kernel))

@[instance_reducible] def slotPlatform : Bindings where
  processor := slotProcessor
  numerical := by
    intro σ
    constructor <;> constructor <;> intros <;> exact throw (.externalFailure "unused numerical operation")
  remainderReduction := .fixed 0
  fxsave := by
    intro σ
    constructor <;> constructor <;> intros <;> exact throw (.externalFailure "unused FXSAVE operation")
  compareMemory := .fixed false false false
  stackReturn := .fixed false false
  memoryType := { MemoryType.Config.default with mtrrCap := 0 }
  cacheControl := .unavailable
  msrReadAllowedFallback := inferInstance
  msrWriteAllowedFallback := inferInstance
  msrReadFallback := inferInstance
  msrWriteBehaviorFallback := inferInstance
  msrCommitFallback := inferInstance
  portRead := inferInstance
  portWrite := inferInstance
  invalidateAllTranslations := inferInstance
  invalidateTranslations := inferInstance
  cacheInvalidate := inferInstance
  cacheFlush := inferInstance
  cacheWriteback := inferInstance
  prefetch := Bindings.Cache.ignorePrefetch
  stringStride := inferInstance
  timestamp := inferInstance
  daz16 := ⟨fun _ => throw (.externalFailure "unused DAZ16")⟩
  ftz16 := ⟨fun _ => throw (.externalFailure "unused FTZ16")⟩

scoped instance slotProfile : Bindings := slotPlatform

end Harness.Spec.Controller
