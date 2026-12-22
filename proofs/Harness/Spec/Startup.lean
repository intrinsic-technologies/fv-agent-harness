import Harness.Spec.KernelCompat
import Harness.Spec.KernelRun

variable [deployment : Harness.Spec.Deployment]

/-! The NIC may retire DMA during any boot instruction. -/
set_option autoImplicit false

namespace Harness.Spec.Runtime

open Harness.Spec.KernelCompat
open X86 X86.Machine Kernel.Spec Kernel.Spec.World Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Elf Kernel.Spec.PageTable Kernel.Spec.PacketFilter
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution

namespace KernelBootCall

/-- kernel_main pushes RBP, RBX and one alignment word before its calls. -/
def stackEnd := (kernelStackTop c6iMetalLayout).toNat
def returnSp := stackEnd - 8 - 24
def callSp := returnSp - 8
def callPc : Nat := KernelLinkMap.pinned.kernelEntryPc.toNat + 0x2d
def returnPc := callPc + 5
def callee := returnPc + 0xc5e

/-- Stack use below the incoming RSP on the deepest nested path through
attributes, admin_submit, clock_now_ns and arch_rdtsc, including CALLs. -/
def scratchSize : Nat := 328 + 8 + 296 + 8 + 72 + 8 + 8 + 8
def scratchBase := callSp - scratchSize

end KernelBootCall

variable {a : KernelArtifact}

def BootSpan (r : Run a) (i j : Nat) : Prop :=
  i ≤ j ∧ ∀ k, i ≤ k → k < j →
    (r.state k).cpu.CPL = 0 ∧
    Platform.step r.env (steppedWith r.env r.signals r.initial k) =
      .next (r.state (k+1)) (r.obs k) ∧
    (r.obs k).txFrames = [] ∧ (r.obs k).portReads = [] ∧ (r.obs k).portWrites = []

inductive NicResult where
  | online
  | offline
  deriving DecidableEq

structure Cuts (a : KernelArtifact) where
  entry : Run a → Nat → Prop
  returned : Run a → Nat → Nat → NicResult → Prop
  roles : Run a → Nat → NicResult → Prop

def Call (c : Cuts a) (r : Run a) (i : Nat) : Prop :=
  BootSpan r 0 i ∧ (r.state i).cpu.RIP = BitVec.ofNat 64 KernelBootCall.callee ∧
  (r.state i).cpu.GPR[4] = BitVec.ofNat 64 KernelBootCall.callSp ∧ c.entry r i

def Return (c : Cuts a) (r : Run a) (i j : Nat) (out : NicResult) : Prop :=
  i < j ∧ BootSpan r i j ∧ (r.state j).cpu.RIP = BitVec.ofNat 64 KernelBootCall.returnPc ∧
  (r.state j).cpu.GPR[4] = BitVec.ofNat 64 KernelBootCall.returnSp ∧
  (∀ reg : Fin 32, reg ∈ [3, 5, 12, 13, 14, 15] → (r.state j).cpu.GPR[reg] = (r.state i).cpu.GPR[reg]) ∧
  (∀ p : BitVec 64, KernelBootCall.returnSp ≤ p.toNat → p.toNat < KernelBootCall.stackEnd →
    PhysicalMemory.read (r.state j).cpu.external p =
      PhysicalMemory.read (r.state i).cpu.external p) ∧
  c.returned r i j out

def First (c : Cuts a) (r : Run a) (k : Nat) (out : NicResult) : Prop :=
  (r.state k).cpu.CPL = 3 ∧
  a.layout.activeSlotOfCR3 (r.state k).cpu.CR3 = some 0 ∧ c.roles r k out

def Start (c : Cuts a) : Prop :=
  ∀ r : Run a, r.signals = noSignals → ∀ i j out, Call c r i → Return c r i j out →
    ∃ k, j < k ∧ BootSpan r j k ∧ First c r k out

/-- The two supervisor MMIO mappings installed by paging_init. Slot roots share
them and have their own base PD and 32 huge-page PDs. -/
def BootMappings (ram : Ram) : Prop :=
  ramReadU64 ram 0x1a06a00 = 0x1a03023 ∧ ramReadU64 ram 0x1a07a98 = 0x1a08023 ∧
  ramReadU64 ram 0x1a03000 = 0x80000000a800007b ∧
  ramReadU64 ram 0x1a03008 = 0x80000000a800107b ∧
  ramReadU64 ram 0x1a08000 = 0x80000000ea60007b ∧
  (∀ root ∈ c6iMetalLayout.kernelPml4 :: (List.finRange 16).map c6iMetalLayout.slotPml4,
    let pdpt := root + 0x1000
    ramReadU64 ram root = (pdpt ||| (if root = c6iMetalLayout.kernelPml4 then 0x23 else 0x27)) ∧
    ramReadU64 ram (root + 0x800) = 0x1a02023 ∧
    ramReadU64 ram pdpt = 0x1a04023 ∧ ramReadU64 ram (pdpt + 8) = 0 ∧
    ramReadU64 ram (pdpt + 16) = 0x1a06023 ∧ ramReadU64 ram (pdpt + 24) = 0x1a07023 ∧
    ramReadU64 ram (pdpt + 32) = if root = c6iMetalLayout.kernelPml4 then 0 else root + 0x2027) ∧
  ∀ i : Fin 16, ∀ j : Fin 32,
    let root := c6iMetalLayout.slotPml4 i
    ramReadU64 ram (root + BitVec.ofNat 64 (0x1040 + 8*j.val)) =
      root + BitVec.ofNat 64 (0x23027 + 0x1000*j.val)

/-- The metal driver takes no arguments. Its BAR0 is fixed by the platform. -/
structure ColdEntry (r : Run large) (i : Nat) : Prop where
  cpl : (r.state i).cpu.CPL = 0
  root : (r.state i).cpu.CR3 = c6iMetalLayout.kernelPml4
  ret : ramReadU64 (r.state i).cpu.external (BitVec.ofNat 64 KernelBootCall.callSp) =
    BitVec.ofNat 64 KernelBootCall.returnPc
  bar : r.world.nicMmioBase = 0xa8000000#64
  call : 0 < i ∧ (r.state (i-1)).cpu.RIP = BitVec.ofNat 64 KernelBootCall.callPc ∧
    (r.state (i-1)).cpu.GPR[4] = BitVec.ofNat 64 KernelBootCall.returnSp
  roots : BootMappings (r.state i).cpu.external
  nmi : ramReadU64 (r.state i).cpu.external 0x120202c = 0x1209000 ∧
    PhysicalMemory.read (r.state i).cpu.external 0x1201024 = some 2
  backed : ∀ p, DeclaredMemory large r.world p →
    (PhysicalMemory.read (r.state i).cpu.external p).isSome
  loaded : ∀ p v, ElfReadOnlyByte large.kernelBytes p v →
    PhysicalMemory.read (r.state i).cpu.external p = some v
  config : ramReadBytes (r.state i).cpu.external 0x20d000 496 =
    ramReadBytes r.initial.cpu.external 0x20d000 496
  template : ramReadBytes (r.state i).cpu.external KernelLinkMap.pinned.filterCfgAddr 24 =
    deployment.destination.bytes
  zero : ∀ p : BitVec 64, 0x62a988 ≤ p.toNat → p.toNat < 0x62a9f0 →
    PhysicalMemory.read (r.state i).cpu.external p = some 0
  step : (r.state i).stepNum = i
  time : (r.state i).tsc = r.env.clock.sample i
  rate : ramReadU64 (r.state i).cpu.external KernelLinkMap.pinned.tscMhzAddr = 2900
  epoch : ramReadU64 (r.state i).cpu.external 0x629970 = BitVec.ofNat 64 r.env.bootEpochSec.toNat
  ticks : ∃ j < i, (r.state j).cpu.RIP = 0x2074f0 ∧
    ramReadU64 (r.state i).cpu.external 0x629968 = r.env.clock.sample j
  idle : ∃ cfg : Ena.Config,
    enaConfigAt r.world.deviceMac r.world.nicMmioBase c6iMetalLayout.nicDma = some cfg ∧
    cfg.mmioBase = 0xa8000000#64 ∧ cfg.dma = c6iMetalLayout.nicDma ∧
    cfg.mac = r.world.deviceMac ∧ (r.state i).nic = ⟨cfg, {}⟩ ∧
    (∀ off ∈ Ena.triggers,
      ramReadU32 (r.state i).cpu.external (cfg.mmioBase + BitVec.ofNat 64 off) = Ena.sentinel)
  cursor : (r.state i).rxCursor = 0
  devices : ∀ p, NicMemory large r.world p ∨ UartMemory p →
    PhysicalMemory.read (r.state i).cpu.external p = PhysicalMemory.read r.initial.cpu.external p
  quiet : ∀ j < i, (r.obs j).rxFrames = [] ∧ (r.obs j).mmioWrites = [] ∧
    (r.obs j).uartWrites = []

def entry : Run large → Nat → Prop := ColdEntry

namespace Driver

abbrev RunLarge := Run large

def filterBase := KernelLinkMap.pinned.adoptedFilterAddr
def onlineAddr := KernelLinkMap.pinned.nicOnlineFlag
def tailAddr := KernelLinkMap.pinned.adminCountAddr
def resultAddr := onlineAddr + 4

def octets (m : MacAddr) : ByteArray := ⟨#[m.b0, m.b1, m.b2, m.b3, m.b4, m.b5]⟩

def FilterAt (ram : Ram) (cfg : FilterConfig) : Prop :=
  ramReadBytes ram filterBase 6 = octets cfg.nextHopMac ∧
  ramReadBytes ram (filterBase + 6) 6 = octets cfg.nicMac ∧
  ramReadU32 ram (filterBase + 12) = cfg.localIpBe ∧
  ramReadU32 ram (filterBase + 16) = cfg.providerIpBe ∧
  ramReadU16 ram (filterBase + 20) = cfg.providerPort ∧
  ramReadU16 ram (filterBase + 22) = 0

def region (lo size : Nat) (p : BitVec 64) : Prop :=
  lo ≤ p.toNat ∧ p.toNat < lo + size

def scratch (p : BitVec 64) : Prop :=
  region KernelBootCall.scratchBase KernelBootCall.scratchSize p

/-- The driver zeroes DMA_AQ through DMA_END and may write the MMIO response word. -/
def mayChange (p : BitVec 64) : Prop :=
  scratch p ∨ region filterBase.toNat 48 p ∨ region 0x1600000 8 p ∨
  region 0x1601000 0x20000 p ∨ region 0xa8000000 0x2000 p ∨ Uart.page.contains p

def stableFlags (f : BitVec 64) : BitVec 64 := f &&& ~~~0x8d5#64

structure Frame (x y : PlatformState) : Prop where
  controls : SystemRegistersEq x.cpu y.cpu
  cpl : y.cpu.CPL = 0
  flags : stableFlags y.cpu.RFLAGS = stableFlags x.cpu.RFLAGS
  mxcsr : y.cpu.MXCSR = x.cpu.MXCSR
  tag : y.cpu.FP87_Tag_Word = x.cpu.FP87_Tag_Word
  fp : y.cpu.FP87_Control = x.cpu.FP87_Control
  backing : ∀ p, (PhysicalMemory.read x.cpu.external p).isSome →
    (PhysicalMemory.read y.cpu.external p).isSome
  unchanged : ∀ p, ¬ mayChange p →
    PhysicalMemory.read y.cpu.external p = PhysicalMemory.read x.cpu.external p

def events (r : RunLarge) (i j : Nat) : List StepObs :=
  (List.range' i (j-i)).map r.obs

def writes (r : RunLarge) (i j : Nat) := (events r i j).flatMap StepObs.mmioWrites
def frames (r : RunLarge) (i j : Nat) := (events r i j).flatMap StepObs.rxFrames

def aqWrites (n : Nat) : List Ena.MmioWriteEvent :=
  (List.range n).map fun k => ⟨Ena.Reg.aqDb, (k+1).toUInt32⟩

def queueWrites (es : List Ena.MmioWriteEvent) : List Ena.MmioWriteEvent :=
  es.filter fun e => e.offset == Ena.Reg.aqDb || e.offset == 0x1040 || e.offset == 0x1044

def completed (ram : Ram) (id : Nat) : Prop :=
  let p := BitVec.ofNat 64 (0x1602000 + 64*id)
  ramReadU16 ram p = id.toUInt16 ∧ ramReadU16 ram (p+2) = 0x100

def consumedPosts (es : List StepObs) : Nat :=
  let positions := (es.flatMap StepObs.deviceJournal).filterMap fun w =>
    match w.cause with
    | .payload pos _ => some pos
    | _ => none
  positions.eraseDups.length

structure Active (r : RunLarge) (i j : Nat) : Prop where
  published : PublishedStatus r.state r.obs j true
  valid : MacAddr.isValidUnicast r.world.deviceMac = true
  reported : ∃ k, i ≤ k ∧ k < j ∧ ReportedMac r.world (r.state (k+1))
  effective : FilterAt (r.state j).cpu.external r.world.netCfg
  adopted : ramReadBytes (r.state j).cpu.external KernelLinkMap.pinned.adoptedMacAddr 6 =
    r.world.deviceMac.toBytes
  active : ramReadU32 (r.state j).cpu.external resultAddr = 5
  submitted : ramReadU16 (r.state j).cpu.external tailAddr = 11
  success : ∀ id : Fin 11, completed (r.state j).cpu.external id.val
  kicks : queueWrites (writes r i j) = aqWrites 10 ++ [⟨0x1044, 32⟩, ⟨0x2c, 11⟩]
  queues :
    let m := (r.state j).cpu.external
    ramReadU16 m 0x1602148 = 0 ∧ ramReadU16 m 0x1602188 = 0 ∧
    ramReadU16 m 0x16021c8 = 1 ∧ ramReadU16 m 0x1602208 = 0 ∧
    ramReadU32 m 0x160218c = 0x1040 ∧ ramReadU32 m 0x160220c = 0x1044 ∧
    ramReadU16 m KernelLinkMap.pinned.rxHeadAddr = 0 ∧
    ramReadU16 m (KernelLinkMap.pinned.rxHeadAddr + 2) = 32
  rx : ∃ q, (r.state j).nic.dev.rx = some q ∧
    q.posted = 32 ∧
    let consumed := consumedPosts (events r i j)
    (r.state j).nic.dev.ctrl.rxPool.length + consumed = 32 ∧ (frames r i j).length ≤ consumed

/-- A failed command may already have posted buffers: offline does not imply empty DMA. -/
structure Failed (r : RunLarge) (i j : Nat) : Prop where
  disabled : ramReadU32 (r.state j).cpu.external onlineAddr = 0
  stage :
    let m := (r.state j).cpu.external
    let n := (ramReadU16 m tailAddr).toNat
    let code := ramReadU32 m resultAddr
    (code = 2 ∧ n = 0) ∨ (code = 3 ∧ 1 ≤ n ∧ n ≤ 11) ∨
      (code = 4 ∧ (n = 10 ∨ n = 11))
  noSend : ∀ e ∈ writes r i j, e.offset ≠ 0x1040
  device : (r.state j).nic.cfg.mac = r.world.deviceMac ∧ (r.state j).nic.dev.resetting = true

end Driver

structure NicReturn (r : Driver.RunLarge) (i j : Nat) (out : NicResult) : Prop where
  frame : Driver.Frame (r.state i) (r.state j)
  config : (r.state j).nic.cfg = (r.state i).nic.cfg
  cursor : (r.state j).rxCursor = (r.state i).rxCursor + (Driver.frames r i j).length
  arrivals : ∀ k, i ≤ k → k < j → ∀ f ∈ (r.obs k).rxFrames,
    r.env.rxFrames (r.state k).stepNum = some f ∧
    ∃ t, i ≤ t ∧ t ≤ k ∧ (⟨0x1044, 32⟩ : Ena.MmioWriteEvent) ∈ (r.obs t).mmioWrites
  result : match out with
    | .online => Driver.Active r i j
    | .offline => Driver.Failed r i j

def returned : Run large → Nat → Nat → NicResult → Prop :=
  NicReturn

namespace Roles

def procAddr (i : Fin 16) : BitVec 64 := BitVec.ofNat 64 (0x20d210 + i.val * 912)

omit deployment in
theorem procAddr_eq (i : Fin 16) : procAddr i = Transport.proc KernelLinkMap.pinned i := by
  change BitVec.ofNat 64 (0x20d210 + i.val * 912) = BitVec.ofNat 64 (0x20d210 + 912 * i.val)
  rw [Nat.mul_comm i.val]

/-- One-based ofile number. Zero denotes an entirely empty descriptor. -/
def descriptor := Transport.endpoint

def descriptors (m : Ram) : Prop :=
  ∀ (i : Fin 16) (fd : Fin 32),
    let ofile := descriptor i.val fd.val
    ramReadU32 m (procAddr i + BitVec.ofNat 64 (KernelLinkMap.pinned.procFdsOff + 4 * fd.val)) =
      (if ofile = 0 then 0 else (0x20000 + ofile).toUInt32)

def channels (m : Ram) : Prop :=
  (∀ i : Fin 16,
    let p := Transport.pipeAddr KernelLinkMap.pinned i.val
    let used : UInt32 := if i.val < 4 then 1 else 0
    ramReadU32 m p = used ∧ ramReadU32 m (p+4) = used ∧ ramReadU32 m (p+8) = used ∧
    ramReadU32 m (p+12) = 0 ∧ ramReadU32 m (p+16) = 0) ∧
  (∀ j : Fin 128,
    let o := Transport.openFileAddr KernelLinkMap.pinned j.val
    if j.val < 8 then
      ramReadU32 m o = 1 ∧ ramReadU32 m (o+4) = (3 + j.val%2).toUInt32 ∧
      ramReadU32 m (o+8) = (j.val/2).toUInt32 ∧ ramReadU32 m (o+12) = (j.val%2).toUInt32 ∧
      ramReadU64 m (o+16) = 0
    else ramReadU64 m o = 0 ∧ ramReadU64 m (o+8) = 0 ∧ ramReadU64 m (o+16) = 0)

def image (w : InitialWorld) (i : Fin 16) : ByteArray :=
  if i.val = 0 then w.elfService else if i.val = 1 then w.elfTools else w.elfController

def context (w : InitialWorld) (m : Ram) (i : Fin 16) : Prop :=
  let p := procAddr i
  let sp := c6iMetalLayout.slotBase i + 0x3feffc0
  let arg := (if i.val = 0 then "service" else if i.val = 1 then "tools" else "core").toUTF8.push 0
  ramReadU32 m (p+688) = 1 ∧ ramReadU32 m (p+692) = (i.val+1).toUInt32 ∧
  ramReadU32 m (p+696) = 0 ∧ ramReadU32 m (p+700) = (i.val+1).toUInt32 ∧
  ramReadU32 m (p+704) = (if i.val = 0 then 1 else 0) ∧
  ramReadU32 m (p+708) = (if i.val = 1 then 1 else 0) ∧
  ramReadU32 m (p+712) = (if i.val = 1 then 1 else 0) ∧
  ramReadU32 m (p+716) = (if i.val = 0 then 0 else 1) ∧
  ramReadU32 m (p+724) = (if i.val = 1 then 3 else 0) ∧
  ramReadU64 m (p+728) = c6iMetalLayout.slotPml4 i ∧ ramReadU64 m (p+736) = 0 ∧
  ramReadU64 m (p+768) = 0 ∧
  (∀ j : Fin 17, ramReadU64 m (p + BitVec.ofNat 64 (512+8*j.val)) = 0) ∧
  ramReadU64 m (p+648) = BitVec.ofNat 64 (baU64LE (image w i) 24) ∧
  ramReadU64 m (p+656) = 0x2b ∧ ramReadU64 m (p+664) = 2 ∧
  ramReadU64 m (p+672) = 0x103feffc0 ∧ ramReadU64 m (p+680) = 0x23 ∧
  ramReadU64 m sp = 1 ∧ ramReadU64 m (sp+8) = 0x103fefff0 ∧
  (∀ j : Fin 4, ramReadU64 m (sp + BitVec.ofNat 64 (16+8*j.val)) = 0) ∧
  ramReadBytes m (sp+48) arg.size = arg

def tables (w : InitialWorld) (m : Ram) : Prop :=
  ramReadU32 m KernelLinkMap.pinned.currentSlotAddr = 0 ∧ ramReadU32 m 0x20d1f4 = 4 ∧ ramReadU32 m 0x20d1f8 = 0 ∧
  ramReadU32 m 0x4292f0 = 3 ∧ ramReadU32 m (0x222ae0+32) = 2 ∧
  ramReadU32 m (0x222ae0+3*8296+32) = 1 ∧
  ramReadU64 m (0x222ae0+2*8296) = 3 ∧ ramReadU32 m (0x222ae0+2*8296+16) = 0x8100 ∧
  ramReadU32 m (0x222ae0+2*8296+20) = 0 ∧
  (∀ i : Fin 16, if i.val < 3 then context w m i else
    ramReadU32 m (procAddr i+688) = 0 ∧ ramReadU32 m (procAddr i+704) = 0) ∧
  descriptors m ∧ channels m

end Roles

def roles (r : Run large) (k : Nat) (out : NicResult) : Prop :=
  let s := r.state k
  let online := decide (out = .online)
  FirstUser r.state k ∧ s.cpu.CR3 = c6iMetalLayout.slotPml4 0 ∧
  s.cpu.RIP = BitVec.ofNat 64 (baU64LE r.world.elfService 24) ∧
  s.cpu.GPR[4] = 0x103feffc0 ∧ Roles.tables r.world s.cpu.external ∧
  PublishedStatus r.state r.obs k online ∧ serviceStartPageMapped s ∧ (∀ i, userMappingsConfined s i) ∧
  ramReadBytes s.cpu.external privatePage.base 4096 =
    startPage r.world.deviceMac online ∧
  ∀ i : Fin 4096, PhysicalMemory.read s.cpu.external
    (bootScratch.base + BitVec.ofNat 64 i.val) = some 0

def cuts : Cuts large := ⟨entry, returned, roles⟩

theorem RoleGates.initialOfFirst {r : Run large} {k : Nat} {out : NicResult}
    (h : First cuts r k out) : Transport.initialTopology KernelLinkMap.pinned r.state k := by
  have role : roles r k out := h.2.2
  obtain ⟨user, _, _, _, table, _, mapped, _⟩ := role
  obtain ⟨current, _, _, _, _, _, _, _, _, procs, desc, pipes, objects⟩ := table
  have original (i : Fin 16) (hi : i.val < 3) :
      Transport.original KernelLinkMap.pinned r.state k i ∧
      Transport.procField KernelLinkMap.pinned (r.state k) i KernelLinkMap.pinned.procStateOff = 1 := by
    have row := procs i
    rw [ite_eq_left hi] at row
    obtain ⟨state, pid, _, uid, net, fs, fork, _⟩ := row
    have live : Transport.procField KernelLinkMap.pinned (r.state k) i
        KernelLinkMap.pinned.procStateOff = 1 := by
      rw [Transport.procField, ← Roles.procAddr_eq]
      exact state
    refine ⟨⟨hi, k, Nat.le_refl _, user, ?_⟩, live⟩
    intro j kj jk
    have : j = k := Nat.le_antisymm jk kj
    subst j
    refine ⟨Or.inl live, ?_⟩
    simp only [Transport.procField, ← Roles.procAddr_eq]
    exact ⟨pid, uid, net, fs, fork⟩
  refine ⟨⟨(original 0 (by decide)).1, h.2.1, current⟩, mapped, ?_, ?_, ?_, ?_⟩
  · intro i
    split
    · exact original i (by assumption)
    · rename_i hi
      have row := procs i
      rw [ite_eq_right hi] at row
      rw [Transport.procField, ← Roles.procAddr_eq]
      exact row.1
  · intro i fd
    have row := desc i fd
    simp only [Transport.fdAddr, ← Roles.procAddr_eq]
    exact row
  · intro p
    have row := pipes ⟨p.val, by omega⟩
    dsimp only at row
    rw [ite_eq_left p.isLt] at row
    exact row
  · intro n
    have row := objects ⟨n.val, by omega⟩
    dsimp only at row
    rw [ite_eq_left n.isLt] at row
    exact row

end Harness.Spec.Runtime
