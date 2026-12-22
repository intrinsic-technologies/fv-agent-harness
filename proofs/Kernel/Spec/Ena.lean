import X86.Machine.Ram
import Kernel.Spec.Layout
import Kernel.Spec.PacketFilter

/-! AWS Elastic Network Adapter on bare-metal `c6i.metal`. Wire layouts and bit assignments follow
Linux's `ena_regs_defs.h`, `ena_admin_defs.h`, `ena_common_defs.h` and `ena_eth_io_defs.h`.
Every supported MMIO store is an aligned 32-bit write. -/

namespace Kernel.Spec.Ena

open X86.Machine

def barSize : Nat := Layout.enaBarSize
def sentinel : UInt32 := 0xffffffff

namespace Reg
def ver      := 0x00
def ctrlVer  := 0x04
def caps     := 0x08
def aqBase   := 0x10
def aqCaps   := 0x18
def acqBase  := 0x20
def acqCaps  := 0x28
def aqDb     := 0x2c
def acqTail  := 0x30
def aenqCaps := 0x34
def aenqBase := 0x38
def aenqHead := 0x40
def intrMask := 0x4c
def devCtl   := 0x54
def devSts   := 0x58
def mmioRead := 0x5c
def mmioResp := 0x60
def txSqDb   := 0x1040
def rxSqDb   := 0x1044
end Reg

structure Config where
  mac          : PacketFilter.MacAddr
  mmioBase     : BitVec 64 := BitVec.ofNat 64 Layout.enaBarLo
  dma          : Layout.PhysRange := Layout.c6iMetalLayout.nicDma
  barAligned   : mmioBase.toNat % Layout.enaBarSize = 0
  inPciHole    : Layout.enaBarLo ≤ mmioBase.toNat ∧ mmioBase.toNat + Layout.enaBarSize ≤ Layout.enaBarEnd
  dmaBelowHole : dma.base.toNat + dma.size ≤ Layout.enaBarLo

def Config.dmaBase (cfg : Config) : Nat := cfg.dma.base.toNat
def Config.dmaEnd (cfg : Config) : Nat := cfg.dmaBase + cfg.dma.size
def Config.bar0Range (cfg : Config) : Layout.PhysRange := ⟨cfg.mmioBase, Layout.enaBarSize⟩

def Config.inDma (cfg : Config) (addr len : Nat) : Bool :=
  cfg.dmaBase ≤ addr && addr + len ≤ cfg.dmaEnd

/-- Only a name for the region set aside for the device. The device model does not confine itself
to it: there is no IOMMU, so the device reads and writes whatever physical address the driver
programs into a BAR0 register, an admin command, or a descriptor. -/
def Config.writable (cfg : Config) (addr : BitVec 64) : Prop :=
  cfg.dma.contains addr ∨ cfg.bar0Range.contains addr

instance (cfg : Config) (addr : BitVec 64) : Decidable (cfg.writable addr) := by
  unfold Config.writable Layout.PhysRange.contains
  infer_instance

/-- Counters are absolute; only their low 16 bits appear in doorbells and head writebacks. -/
structure IoQueue where
  cqBase : Nat
  depth  : Nat
  cqId   : Nat := 0
  cqLive : Bool := true
  sqBase : Option Nat := none
  head   : Nat := 0
  posted : Nat := 0
  deriving Repr, Inhabited

/-- Only the device-owned phase bit is replaced; no equality of RSS hashes is assumed. -/
structure RxMetadata where
  status   : UInt32 := 0x4c000000
  hash     : UInt32 := 0
  offset   : UInt8 := 0
  reserved : UInt8 := 0
  deriving DecidableEq, Repr, Inhabited

/-- Ranks are relative to the remaining pool, in order. Each fragment owns a separate
descriptor and its length counts payload bytes only. -/
structure RxPart where
  rank     : Nat
  len      : Nat
  metadata : RxMetadata
  deriving DecidableEq, Repr, Inhabited

inductive RxAction where
  | ignore
  | bufferOnly (first count : Nat)
  | deliver
  | fragments (parts : List RxPart)
  deriving DecidableEq, Repr, Inhabited

/-- Scratch data written into an unconsumed posted RX buffer, independent of packet delivery.
Neither a physical destination nor an ownership token can be chosen directly. -/
structure RxWrite where
  rank   : Nat
  offset : Nat
  bytes  : ByteArray
  deriving Inhabited

structure RxCompletion where
  id       : Nat
  len      : Nat
  metadata : RxMetadata
  position : Nat := 0
  first    : Nat := 0
  producer : Nat := 0
  deriving Repr, Inhabited

/-- No fairness or completion-before-user premise is imposed; a request may be held
indefinitely. -/
structure Input where
  readReady     : Bool := true
  adminReady    : Bool := true
  adminError    : UInt8 := 0
  badCommandId  : Bool := false
  adminExtended : UInt16 := 0
  badAdminPhase : Bool := false
  badAdminFlags : Bool := false
  event         : Option ByteArray := none
  eventReady    : Bool := true
  txFetchReady  : Bool := true
  txReady       : Bool := true
  /-- Delay RXCQ publication to a later step. -/
  splitRx       : Bool := false
  rxReady       : Bool := true
  rxMetadata    : ByteArray → RxMetadata := fun _ => { status := 0x0c000000 }
  rxChoice      : ByteArray → Nat := fun _ => 0
  rxAction      : ByteArray → RxAction := fun _ => .deliver
  rxWrites      : List RxWrite := []

structure RxDescription where
  size     : Nat
  action   : RxAction
  rank     : Nat := 0
  metadata : RxMetadata := {}
  split    : Bool := false
  deriving DecidableEq, Repr, Inhabited

def RxMetadata.nonHash (md : RxMetadata) : RxMetadata := { md with hash := 0 }

def Input.nonHashDescription (u : Input) (f : ByteArray) : RxDescription :=
  match u.rxAction f with
  | .ignore => { size := f.size, action := .ignore }
  | .bufferOnly first count =>
    { size := f.size, action := .bufferOnly first count, rank := u.rxChoice f }
  | .deliver =>
    { size := f.size, action := .deliver, rank := u.rxChoice f,
      metadata := (u.rxMetadata f).nonHash, split := u.splitRx }
  | .fragments parts =>
    { size := f.size, split := u.splitRx,
      action := .fragments (parts.map fun p => { p with metadata := p.metadata.nonHash }) }

structure ControllerState where
  hostSet        : Bool := false
  /-- On `c6i.metal`, `GET_FEATURE 26` reports `0xff` after reset, yet no AENQ events are emitted
  until `SET_FEATURE 26` is sent (measured on hardware). -/
  aenqConfigured : Bool := false
  groups         : Nat := 0xff
  credits        : Nat := 0
  produced       : Nat := 0
  link           : Bool := false
  mtu            : Nat := 0
  rss            : Bool := false
  disabled       : Bool := false
  /-- Sticky. Unlike a wedge, real ENA recovers cleanly after invalid admin commands. -/
  failed         : Bool := false
  /-- Hardware admin-queue wedge, e.g. `DESTROY_CQ` while its paired SQ is still live (measured on
  hardware). Cleared only by a full `DEV_CTL` reset. -/
  wedged         : Bool := false
  /-- `c6i.metal` supports up to 32 CQs. -/
  extraCqs       : List Nat := []
  readRequest    : Option Nat := none
  adminTail      : Option Nat := none
  pendingEvents  : List (Array UInt8) := []
  txTail         : Option Nat := none
  txPending      : List Nat := []
  txCompleted    : Nat := 0
  /-- In-flight TX completions still drain across a `DEV_CTL = 1` reset. -/
  txCqBase       : Nat := 0
  txDepth        : Nat := 0
  txSqDestroyed  : Bool := false
  txCqDestroyed  : Bool := false
  pendingRx      : Option RxCompletion := none
  rxBacklog      : List RxCompletion := []
  rxPool         : List (Nat × Array UInt8) := []
  deriving Repr, Inhabited

structure Device where
  ctrl          : ControllerState := {}
  resetting     : Bool := false
  resetFinished : Bool := false
  adminHead     : Nat := 0
  tx            : Option IoQueue := none
  rx            : Option IoQueue := none
  deriving Repr, Inhabited

def Device.txFenced (d : Device) : Bool :=
  d.ctrl.txSqDestroyed && d.ctrl.txCqDestroyed && !d.ctrl.failed &&
    d.adminHead == 13 && d.ctrl.adminTail.isNone && d.tx.isNone &&
    d.ctrl.txTail.isNone && d.ctrl.txPending.length ≤ 1

def RxCompletion.nonHash (c : RxCompletion) : RxCompletion :=
  { c with metadata := c.metadata.nonHash }

def Device.nonHash (d : Device) : Device :=
  { d with ctrl := { d.ctrl with
      pendingRx := d.ctrl.pendingRx.map RxCompletion.nonHash
      rxBacklog := d.ctrl.rxBacklog.map RxCompletion.nonHash } }

inductive DmaCause where
  | other
  | aenq (producer : Nat)
  | bufferOnly (position id : Nat)
  | payload (position id : Nat)
  | rxCq (position id producer : Nat)
  | txCq (id producer : Nat) (fenced : Bool)
  deriving DecidableEq, Repr, Inhabited

structure DmaWrite where
  cause : DmaCause
  addr  : BitVec 64
  value : UInt8
  deriving DecidableEq, Repr, Inhabited

def replayWrites (before : Ram) (ws : List DmaWrite) : Ram :=
  ws.foldl (fun r w => r.insert w.addr w.value) before

structure MmioWriteEvent where
  offset : Nat
  value  : UInt32
  deriving DecidableEq, Repr

structure Step (cfg : Config) (before : Ram) where
  nic        : Device
  ram        : Ram
  mmioWrites : List MmioWriteEvent := []
  txFrames   : List ByteArray := []
  rxFrames   : List ByteArray := []
  journalRev : List DmaWrite := []
  replayed   : replayWrites before journalRev.reverse = ram

def Step.journal (s : Step cfg r) : List DmaWrite := s.journalRev.reverse

theorem replayWrites_untouched (before : Ram) (ws : List DmaWrite) (a : BitVec 64)
    (h : ∀ w ∈ ws, w.addr ≠ a) : (replayWrites before ws)[a]? = before[a]? := by
  induction ws generalizing before with
  | nil => rfl
  | cons w ws ih =>
    have hne : w.addr ≠ a := h w (List.mem_cons_self ..)
    have hrest := ih (before.insert w.addr w.value) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [replayWrites, List.foldl_cons] at hrest ⊢
    rw [hrest]
    simp [Std.ExtHashMap.getElem?_insert, hne]

theorem Step.untouched (s : Step cfg r) (a : BitVec 64) (h : ∀ w ∈ s.journal, w.addr ≠ a) :
    s.ram[a]? = r[a]? := by
  rw [← s.replayed]
  exact replayWrites_untouched r s.journalRev.reverse a h

private def start (cfg : Config) (nic : Device) (ram : Ram) : Step cfg ram :=
  { nic, ram, replayed := rfl }

private def putByte (s : Step cfg r) (pa : Nat) (b : UInt8)
    (cause : DmaCause := .other) : Step cfg r :=
  let k := BitVec.ofNat 64 pa
  { s with
    ram := s.ram.insert k b
    journalRev := ⟨cause, k, b⟩ :: s.journalRev
    replayed := by
      simp only [List.reverse_cons, replayWrites, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
      exact congrArg (fun x : Ram => x.insert k b) s.replayed }

private def putField (s : Step cfg r) (addr len val : Nat)
    (cause : DmaCause := .other) : Step cfg r :=
  (List.range len).foldl (init := s) fun t i =>
    putByte t (addr + i) ((val >>> (8 * i)).toUInt8) cause

private def putBytes (s : Step cfg r) (addr : Nat) (data : ByteArray)
    (cause : DmaCause := .other) : Step cfg r :=
  (List.range data.size).foldl (init := s) fun t i => putByte t (addr + i) data[i]! cause

private def readBytes (ram : Ram) (addr len : Nat) : Option ByteArray := do
  let mut b := ByteArray.emptyWithCapacity len
  for i in [0:len] do
    let v ← ram[BitVec.ofNat 64 (addr + i)]?
    b := b.push v
  return b

private def field (b : ByteArray) (off : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => b[off]!.toNat + 256 * field b (off + 1) n

def Device.rxPoolHasId (d : Device) (id : Nat) : Bool :=
  d.ctrl.rxPool.any fun p => field ⟨p.2⟩ 4 2 == id

private def regWord (cfg : Config) (ram : Ram) (off len : Nat) : Nat :=
  ((readBytes ram (cfg.mmioBase.toNat + off) len).map (fun b => field b 0 len)).getD 0

private def setReg (s : Step cfg r) (off val : Nat) : Step cfg r :=
  putField s (cfg.mmioBase.toNat + off) 4 val

def Config.ver (_cfg : Config) : Nat := 0x0000000a
def Config.ctrlVer (_cfg : Config) : Nat := 0x01000001
def Config.caps (_cfg : Config) : Nat := 0x3028

def Config.sqDb (_cfg : Config) (tx : Bool) : Nat :=
  if tx then Reg.txSqDb else Reg.rxSqDb

/-- `c6i.metal` keeps `READY` (bit 0) asserted alongside `RESET_IN_PROGRESS` (bit 3) while
`DEV_CTL = 1`. -/
private def status (d : Device) : Nat :=
  if d.resetting then 9 else 1

/-- On `c6i.metal`, `ACQ_TAIL` stays `0` on direct reads. -/
private def readReg (s : Step cfg r) (off : Nat) : Nat :=
  if off == Reg.ver then cfg.ver
  else if off == Reg.ctrlVer then cfg.ctrlVer
  else if off == Reg.caps then cfg.caps
  else if off == Reg.devSts then status s.nic
  else if off == Reg.acqTail then 0
  else regWord cfg s.ram off 4

def triggers : List Nat :=
  [Reg.devCtl, Reg.mmioRead, Reg.aqDb, Reg.txSqDb, Reg.rxSqDb, Reg.aenqHead]

def initializeBar0 (cfg : Config) (ram : Ram) : Step cfg ram :=
  let s := (List.range barSize).foldl (init := start cfg {} ram) fun t i =>
    putByte t (cfg.mmioBase.toNat + i) 0
  let s := setReg (setReg (setReg (setReg s Reg.ver cfg.ver) Reg.ctrlVer cfg.ctrlVer)
    Reg.caps cfg.caps) Reg.devSts 1
  triggers.foldl (init := s) fun t off => setReg t off sentinel.toNat

private def reset (s : Step cfg r) (value : Nat) : Step cfg r :=
  let old := s.nic.ctrl
  let txCqLive := (s.nic.tx.map (·.cqLive)).getD true
  let draining : ControllerState :=
    if txCqLive && !old.txPending.isEmpty then
      { txPending := old.txPending, txCompleted := old.txCompleted,
        txCqBase := old.txCqBase, txDepth := old.txDepth }
    else {}
  if value &&& 1 != 0 then
    let s := { s with nic := { resetting := true, ctrl := draining } }
    let clear := [Reg.aqBase, Reg.aqBase + 4, Reg.aqCaps, Reg.acqBase, Reg.acqBase + 4,
                  Reg.acqCaps, Reg.acqTail, Reg.mmioResp, Reg.mmioResp + 4, Reg.intrMask,
                  Reg.aenqCaps, Reg.aenqBase, Reg.aenqBase + 4]
    setReg (clear.foldl (init := s) fun t off => setReg t off 0) Reg.devSts 9
  else if value == 0 && s.nic.resetting then
    let d : Device := { resetFinished := true, ctrl := draining }
    setReg { s with nic := d } Reg.devSts (status d)
  else s

/-- Offsets that answer readless MMIO on real AWS `c6i.metal`. The others time out and never
expose the model's trigger sentinel. -/
private def readlessReadable (alignedOff : Nat) : Bool :=
  alignedOff ∈ [0x00, 0x04, 0x08, 0x0c, 0x10, 0x14, 0x18, 0x20, 0x24, 0x28, 0x34, 0x4c, 0x58]

/-- The response goes to whatever address the driver left in `MMIO_RESP`, even unaligned (measured at
`base+1` and `base+2`), and is not checked against the DMA window. -/
private def readless (s : Step cfg r) (value : Nat) : Step cfg r :=
  let off := value / 65536
  let alignedOff := off - off % 4
  let addr := regWord cfg s.ram Reg.mmioResp 8
  if readlessReadable alignedOff then
    let v := readReg s alignedOff
    let s := putField (putField s (addr + 4) 4 v) (addr + 2) 2 off
    putField s addr 2 (value % 65536)
  else s

private def phase (head depth : Nat) := 1 - ((head / depth) % 2)
private def ringEntry (base depth stride head : Nat) := base + head % depth * stride

/-- The base is not checked against the DMA window. -/
private def ringValid (_cfg : Config) (base depth _stride : Nat) : Bool :=
  2 ≤ depth && depth ≤ 1024 && depth &&& (depth - 1) == 0 &&
  base % 4096 == 0

private def advance (head doorbell depth : Nat) : Option Nat := do
  guard (doorbell < 65536)
  let n := (doorbell + 65536 - head % 65536) % 65536
  guard (n ≤ depth)
  return n

private def queue (d : Device) (tx : Bool) := if tx then d.tx else d.rx
private def withQueue (s : Step cfg r) (tx : Bool) (q : IoQueue) : Step cfg r :=
  { s with nic := if tx then { s.nic with tx := some q } else { s.nic with rx := some q } }

private def withCtrl (s : Step cfg r) (m : ControllerState) : Step cfg r :=
  { s with nic := { s.nic with ctrl := m } }

private def usedCqIds (d : Device) : List Nat :=
  (d.tx.map (·.cqId)).toList ++ (d.rx.map (·.cqId)).toList ++ d.ctrl.extraCqs

private def nextFreeCqId (d : Device) : Option Nat :=
  let used := usedCqIds d
  (List.range 32).find? (fun i => !used.contains i)

private def createCq (s : Step cfg r) (cmd : ByteArray) (out : Nat) : Step cfg r × Nat := Id.run do
  if !s.nic.ctrl.hostSet then return (s, 6)
  let words := field cmd 5 1
  let tx := words == 2
  let depth := field cmd 6 2
  let base := field cmd 12 8
  if field cmd 4 1 != 0 || (!tx && words != 4) || !ringValid cfg base depth (4 * words) then
    return (s, 5)
  let some cid := nextFreeCqId s.nic | return (s, 6)
  let s ←
    if (queue s.nic tx).isNone then
      if tx && !s.nic.ctrl.txPending.isEmpty then return (s, 6)
      let s := if tx then
          withCtrl s { s.nic.ctrl with txCompleted := 0, txCqBase := base, txDepth := depth,
                                       txSqDestroyed := false, txCqDestroyed := false }
        else s
      pure (withQueue s tx { cqBase := base, depth, cqId := cid, cqLive := true })
    else
      pure (withCtrl s { s.nic.ctrl with extraCqs := s.nic.ctrl.extraCqs ++ [cid] })
  let s := putField s (out + 20) 4 0x71c
  return (putField (putField s (out + 8) 2 cid) (out + 10) 2 depth, 0)

private def createSq (s : Step cfg r) (cmd : ByteArray) (out : Nat) : Step cfg r × Nat := Id.run do
  if !s.nic.ctrl.hostSet then return (s, 6)
  let direction := field cmd 4 1
  let tx := direction == 0x20
  let depth := field cmd 10 2
  let base := field cmd 12 8
  let cqIdx := field cmd 8 2
  if (!tx && direction != 0x40) || field cmd 6 1 != 1 || field cmd 7 1 != 1 ||
     !ringValid cfg base depth 16 then return (s, 5)
  let some q := queue s.nic tx | return (s, 6)
  if !q.cqLive || cqIdx != q.cqId then return (s, 6)
  if q.sqBase.isSome then return (s, 6)
  if depth != q.depth then return (s, 5)
  -- SQ-only re-creation on a surviving CQ is unverified on hardware.
  let s := if tx then withCtrl s { s.nic.ctrl with txSqDestroyed := false } else s
  let s := withQueue s tx { q with sqBase := some base, head := 0, posted := 0 }
  return (putField (putField s (out + 8) 2 0) (out + 12) 4 (cfg.sqDb tx), 0)

private def destroySq (s : Step cfg r) (cmd : ByteArray) : Step cfg r × Nat := Id.run do
  let sqIdx := field cmd 4 2
  let dir := (field cmd 6 1) / 32
  let tx := dir == 1
  if (!tx && dir != 2) || sqIdx != 0 then return (s, 6)
  let some q := queue s.nic tx | return (s, 6)
  if q.sqBase.isNone then return (s, 6)
  let m := s.nic.ctrl
  let t :=
    if tx then withCtrl s { m with txSqDestroyed := true, txTail := none }
    else withCtrl s { m with rxPool := [], pendingRx := none, rxBacklog := [] }
  return (withQueue t tx { q with sqBase := none }, 0)

/-- On `c6i.metal`, destroying a CQ while its paired SQ is still live returns `status = 0` and wedges
the admin queue until reset. On RX the live SQ still DMAs payloads into posted buffers
while RXCQ writes stop. Fresh-RX delivery after teardown and re-create is unverified on
hardware (our one probe received no new frame). -/
private def destroyCq (s : Step cfg r) (cmd : ByteArray) : Step cfg r × Nat := Id.run do
  let cqIdx := field cmd 4 2
  let m := s.nic.ctrl
  if let some q := s.nic.tx then
    if q.cqId == cqIdx && q.cqLive then
      if q.sqBase.isSome then
        let t := withCtrl s { m with wedged := true, txTail := none }
        return (withQueue t true { q with cqLive := false }, 0)
      else
        let t := withCtrl s { m with txCqDestroyed := true }
        return ({ t with nic := { t.nic with tx := none } }, 0)
  if let some q := s.nic.rx then
    if q.cqId == cqIdx && q.cqLive then
      if q.sqBase.isSome then
        let t := withCtrl s { m with wedged := true }
        return (withQueue t false { q with cqLive := false }, 0)
      else
        let t := withCtrl s { m with rxPool := [], pendingRx := none, rxBacklog := [] }
        return ({ t with nic := { t.nic with rx := none } }, 0)
  if m.extraCqs.contains cqIdx then
    return (withCtrl s { m with extraCqs := m.extraCqs.erase cqIdx }, 0)
  return (s, 6)

private def hostValid (_cfg : Config) (ram : Ram) (addr : Nat) : Bool :=
  (readBytes ram addr 196).isSome

private def rssValid (_cfg : Config) (ram : Ram) (cmd : ByteArray) : Bool :=
  let base := field cmd 8 8
  field cmd 3 1 &&& 4 != 0 && field cmd 4 4 == 512 &&
    field cmd 24 4 == 7 && (readBytes ram base 512).isSome

private def putWords (s : Step cfg r) (addr : Nat) (ws : List Nat) : Step cfg r :=
  (ws.zipIdx).foldl (init := s) fun t (w, i) => putField t (addr + 4 * i) 4 w

/-- As measured on AWS `c6i.metal`: pre-reset execution and non-sticky error recovery. -/
private def adminCommand (s : Step cfg r) (cmd : ByteArray) (out : Nat) : Step cfg r × Nat :=
  let m := s.nic.ctrl
  let op := field cmd 2 1
  let fid := field cmd 17 1
  let hdrZero := field cmd 16 1 == 0 && field cmd 18 2 == 0
  let a := field cmd 20 4
  let b := field cmd 24 4
  match op with
  | 1 => createSq s cmd out
  | 2 => destroySq s cmd
  | 3 => createCq s cmd out
  | 4 => destroyCq s cmd
  | 8 => -- GET_FEATURE (measured for fid = 0..31)
    if !hdrZero then (s, 5)
    else match fid with
    | 1 => -- DEVICE_ATTRIBUTES (feature mask expands after HOST_ATTR)
      let mac := cfg.mac
      let featLo := if m.hostSet then 0x14205df6 else 0x14205986
      let s := putField (putField s (out + 8) 4 1) (out + 12) 4 10
      let s := putField (putField s (out + 16) 4 featLo) (out + 20) 4 0x1f
      let s := putField (putField s (out + 24) 4 48) (out + 28) 4 64
      let s := putBytes s (out + 32) mac.toBytes
      (putField s (out + 40) 4 9216, 0)
    | 2 => -- MAX_QUEUES_NUM
      (putWords s (out + 8) [32, 1024, 32, 1024, 0, 0, 96, 0x000c0011], 0)
    | 4 => -- LLQ
      (putWords s (out + 8) [32, 1024, 0x00010001, 0x00010005, 0x00020002, 0x00020002, 0, 0x02000003], 0)
    | 5 => (s, 0) -- EXTRA_PROPERTIES_STRINGS
    | 6 => (s, 0) -- EXTRA_PROPERTIES_FLAGS
    | 7 => -- MAX_QUEUES_EXT
      (putWords s (out + 8) [1, 32, 32, 32, 32, 1024, 1024, 2048, 2048, 96, 0x000c0011], 0)
    | 10 => -- RSS_HASH_FUNCTION
      (putWords s (out + 8) [6, 2], 0)
    | 11 => -- STATELESS_OFFLOAD_CONFIG
      (putWords s (out + 8) [3, 7], 0)
    | 12 => -- RSS_INDIRECTION_TABLE
      (putWords s (out + 8) [0x00070007, 0x00010007], 0)
    | 21 => (s, 0) -- feature 21 (no public Linux enum name; returns zero payload / st=0 on c6i.metal)
    | 26 => -- AENQ_CONFIG
      (putWords s (out + 8) [0xff, m.groups], 0)
    | _ => (s, 3)
  | 9 => -- SET_FEATURE
    if !hdrZero then (s, 5)
    else match fid with
    | 12 => -- RSS_INDIRECTION_TABLE
      if rssValid cfg s.ram cmd then (withCtrl s { m with rss := true }, 0) else (s, 5)
    | 14 => -- MTU (0..9216 accepted on c6i.metal; >9216 rejected with status 5)
      if a ≤ 9216 then (withCtrl s { m with mtu := a }, 0) else (s, 5)
    | 26 => -- AENQ_CONFIG (supported groups bitmask = 0xff; re-enableable, as measured)
      if a == 0 && b ≤ 0xff then
        (withCtrl s { m with aenqConfigured := true, groups := b, disabled := (b == 0) }, 0)
      else (s, 5)
    | 28 => -- HOST_ATTR
      if hostValid cfg s.ram (field cmd 20 8) then (withCtrl s { m with hostSet := true }, 0)
      else (s, 5)
    | _ => (s, 3)
  | _ => (s, 3)

private def adminOne (input : Input) (aq acq depth cdepth : Nat) (s : Step cfg r) :
    Option (Step cfg r) := do
  guard (!s.nic.ctrl.wedged)
  let h := s.nic.adminHead
  let cmd ← readBytes s.ram (ringEntry aq depth 64 h) 64
  let out := ringEntry acq cdepth 64 h
  -- Do not publish a zero owner transiently at wrap.
  let s := putField s (out + 4) 60 0
  let corrupt := input.badCommandId
  let badFlags := input.badAdminFlags
  let wrongPhase := input.badAdminPhase
  let ext := input.adminExtended.toNat
  let uncertain := h ≥ 11 && (corrupt || badFlags || wrongPhase || ext != 0)
  let (s, code) := if input.adminError != 0 || uncertain then
    (s, input.adminError.toNat) else adminCommand s cmd out
  -- Hardware masks command_id to 12 bits (measured: 0xABCD -> 0x0BCD).
  let id := (field cmd 0 2 + (if corrupt then 1 else 0)) % 4096
  let s := if code != 0 || corrupt || badFlags || wrongPhase || ext != 0 then
      withCtrl s { s.nic.ctrl with failed := true } else s
  let s := putField (putField s out 2 id) (out + 2) 1 code
  let s := if ext == 0 then s else putField s (out + 4) 2 ext
  let owner := if wrongPhase then 1 - phase h cdepth else phase h cdepth
  -- Real AWS c6i.metal leaves ACQ.sq_head (bytes 6..7) = 0 and never updates BAR0.ACQ_TAIL (0x30).
  let s := putField (putField s (out + 6) 2 0) (out + 3) 1 (owner + if badFlags then 2 else 0)
  return { s with nic := { s.nic with adminHead := h + 1 } }

private def consume (one : α → Option α) (s : α) : Nat → α
  | 0 => s
  | n + 1 => match one s with
    | none => s
    | some t => consume one t n

private def adminNotify (input : Input) (s : Step cfg r) (tail : Nat) : Step cfg r := Id.run do
  if s.nic.ctrl.wedged then return s
  let aq := regWord cfg s.ram Reg.aqBase 8
  let acq := regWord cfg s.ram Reg.acqBase 8
  let ac := regWord cfg s.ram Reg.aqCaps 4
  let cc := regWord cfg s.ram Reg.acqCaps 4
  let d := ac % 65536
  let cd := cc % 65536
  if ac / 65536 != 64 || cc / 65536 != 64 ||
      !ringValid cfg aq d 64 || !ringValid cfg acq cd 64 then return s
  let some n := advance s.nic.adminHead tail (min d cd) | return s
  return consume (adminOne input aq acq d cd) s n

inductive DestroyCommand where
  | sq
  | cq
  deriving DecidableEq, Repr, Inhabited

def DestroyCommand.index : DestroyCommand → Nat
  | .sq => 11
  | .cq => 12

def DestroyCommand.acqEntry (cmd : DestroyCommand) (cfg : Config) : Nat :=
  cfg.dmaBase + 0x2000 + cmd.index * 64

def Device.owedDestroy (d : Device) (cfg : Config) (ram : Ram) : Option DestroyCommand := do
  guard (!d.resetting && d.resetFinished && d.ctrl.disabled &&
    !d.ctrl.failed && d.ctrl.adminTail == some (d.adminHead + 1))
  let cmd ← match d.adminHead with
    | 11 => if !d.ctrl.txSqDestroyed then some DestroyCommand.sq else none
    | 12 => if d.ctrl.txSqDestroyed && !d.ctrl.txCqDestroyed then some DestroyCommand.cq else none
    | _ => none
  let addr := cfg.dmaBase + 0x1000 + cmd.index * 64
  guard (cfg.inDma addr 64 && cfg.inDma (cmd.acqEntry cfg) 64)
  let wire ← readBytes ram addr 64
  let expected := if cmd == .sq then 0x002000000102000b else 0x0104000c
  guard (field wire 0 8 == expected && (wire.extract 8 64).data.all (· == 0))
  return cmd

def Device.destroyJournal (d : Device) (cfg : Config) (ram : Ram) (u : Input) :
    List DmaWrite :=
  match d.owedDestroy cfg ram with
  | none => []
  | some cmd =>
    if u.adminReady then
      let s := withCtrl (start cfg d ram) { d.ctrl with adminTail := none }
      (adminNotify u s (cmd.index + 1)).journal
    else []

structure TxRequest where
  producer : Nat
  id       : Nat
  deriving DecidableEq, Repr, Inhabited

inductive TxOwed where
  | idle
  | unfetched (request : TxRequest) (frame : ByteArray)
  | fetched (request : TxRequest)
  | invalid
  deriving BEq, Inhabited

/-- Duplicate in-flight `req_id` values are permitted (measured on hardware). The payload address is
not checked against the DMA window. -/
private def readTx (cfg : Config) (_d : Device) (ram : Ram) (q : IoQueue) :
    Option (Nat × ByteArray) := do
  let base ← q.sqBase
  guard (ringValid cfg base q.depth 16 && ringValid cfg q.cqBase q.depth 8)
  let desc ← readBytes ram (ringEntry base q.depth 16 q.head) 16
  let ctrl := field desc 0 4
  let metaCtrl := field desc 4 4
  let addr := field desc 8 6
  let len := ctrl % 65536
  guard (ctrl &&& 0xffc00000 == 0x1c000000 + phase q.head q.depth * 0x1000000 &&
         metaCtrl % 2 ^ 22 == 0 && field desc 14 2 == 0 && len > 0)
  let id := ((ctrl / 65536) % 64) * 1024 + metaCtrl / 2 ^ 22
  let frame ← readBytes ram addr len
  return (id, frame)

def Device.owedTx (d : Device) (cfg : Config) (ram : Ram) : TxOwed := Id.run do
  let m := d.ctrl
  if let some tail := m.txTail then
    let some q := d.tx | return .invalid
    let some n := advance q.head tail q.depth | return .invalid
    if n != 0 then
      if n != 1 || !m.txPending.isEmpty || q.head != m.txCompleted || m.txSqDestroyed then
        return .invalid
      let some (id, frame) := readTx cfg d ram q | return .invalid
      return .unfetched ⟨q.head, id⟩ frame
  match m.txPending with
  | [] => return .idle
  | [id] => return if id < 32 then .fetched ⟨m.txCompleted, id⟩ else .invalid
  | _ => return .invalid

private def txOne (s : Step cfg r) : Option (Step cfg r) := do
  let q ← s.nic.tx
  let (id, frame) ← readTx cfg s.nic s.ram q
  let m := s.nic.ctrl
  let t := withCtrl s { m with txPending := m.txPending ++ [id] }
  return withQueue { t with txFrames := frame :: s.txFrames } true { q with head := q.head + 1 }

private def ioNotify (s : Step cfg r) (tx : Bool) (tail : Nat) : Step cfg r := Id.run do
  let some q := queue s.nic tx | return s
  if q.sqBase.isNone then return s
  if tx then
    let some n := advance q.head tail q.depth | return s
    return consume txOne s n
  else
    let some n := advance q.posted tail q.depth | return s
    if q.posted + n > q.head + q.depth then return s
    let updated := withQueue s false { q with posted := q.posted + n }
    let some base := q.sqBase | return s
    if !ringValid cfg base q.depth 16 || !ringValid cfg q.cqBase q.depth 16 then return s
    let some published := (List.range' q.posted n).mapM (fun pos =>
      (readBytes s.ram (ringEntry base q.depth 16 pos) 16).map (fun desc => (pos, desc.data)))
      | return s
    let m := s.nic.ctrl
    let ids := (m.rxPool ++ published).map (fun p => field ⟨p.2⟩ 4 2)
    let pending := (m.pendingRx.toList ++ m.rxBacklog).map (·.id)
    if ¬ (ids ++ pending).Nodup then return s
    return withCtrl updated { m with rxPool := m.rxPool ++ published }

private def capture (cfg : Config) (ram : Ram) (off : Nat) : Option MmioWriteEvent := do
  let word ← readBytes ram (cfg.mmioBase.toNat + off) 4
  let v := (field word 0 4).toUInt32
  guard (v != sentinel)
  return ⟨off, v⟩

private def handle (s : Step cfg r) (e : MmioWriteEvent) : Step cfg r :=
  let s := setReg s e.offset sentinel.toNat
  let value := e.value.toNat
  if e.offset == Reg.devCtl then reset s value
  else
    let m := s.nic.ctrl
    if e.offset == Reg.mmioRead then
      withCtrl s { m with readRequest := some value }
    else if s.nic.resetting then s
    else if e.offset == Reg.aqDb then
      if !m.wedged && m.adminTail.isNone then withCtrl s { m with adminTail := some value } else s
    else if e.offset == Reg.aenqHead then
      let ac := regWord cfg s.ram Reg.aenqCaps 4
      let ad := ac % 65536
      if ad > 0 && m.credits ≤ value && ad ≤ value && value ≤ m.produced + ad then
        withCtrl s { m with credits := value }
      else s
    else if e.offset == Reg.rxSqDb then ioNotify s false value
    else
      match s.nic.tx with
      | none => s
      | some q =>
        if q.sqBase.isNone || !q.cqLive || m.txSqDestroyed then s else
        let old := m.txTail.getD (q.head % 65536)
        match advance q.head old q.depth, advance q.head value q.depth with
        | some posted, some n =>
          if posted ≤ n && n + m.txPending.length ≤ q.depth then
            withCtrl s { m with txTail := some value }
          else s
        | _, _ => s

private def serviceControl (s : Step cfg r) (i : Input) : Step cfg r := Id.run do
  let mut t := s
  if let some request := t.nic.ctrl.readRequest then
    if i.readReady then
      t := readless (withCtrl t { t.nic.ctrl with readRequest := none }) request
  if let some tail := t.nic.ctrl.adminTail then
    if i.adminReady then
      t := adminNotify i (withCtrl t { t.nic.ctrl with adminTail := none }) tail
  let m := t.nic.ctrl
  if let some event := i.event then
    if m.aenqConfigured && event.size == 64 && m.produced + m.pendingEvents.length < m.credits then
      let group := field event 0 2
      if group < 5 && m.groups &&& (1 <<< group) != 0 then
        t := withCtrl t { m with pendingEvents := m.pendingEvents ++ [event.data] }
  let m := t.nic.ctrl
  match m.pendingEvents with
  | data :: rest =>
    let event := ByteArray.mk data
    let aenqBase := regWord cfg t.ram Reg.aenqBase 8
    let aenqCaps := regWord cfg t.ram Reg.aenqCaps 4
    let aenqDepth := aenqCaps % 65536
    if i.eventReady && event.size == 64 && m.produced < m.credits &&
        aenqCaps / 65536 == 64 && ringValid cfg aenqBase aenqDepth 64 then
      let dst := ringEntry aenqBase aenqDepth 64 m.produced
      let up := if field event 0 2 == 0 then field event 16 4 % 2 == 1 else m.link
      let cause := DmaCause.aenq m.produced
      t := putBytes t dst (event.extract 0 4) cause
      t := putBytes t (dst + 5) (event.extract 5 64) cause
      t := putField t (dst + 4) 1 (field event 4 1 / 2 * 2 + phase m.produced aenqDepth) cause
      t := withCtrl t { m with pendingEvents := rest, produced := m.produced + 1, link := up }
  | [] => pure ()
  return t

private def writeRxCq (s : Step cfg r) (q : IoQueue) (c : RxCompletion) : Step cfg r :=
  let out := ringEntry q.cqBase q.depth 16 q.head
  let md := c.metadata
  let cause := DmaCause.rxCq c.position c.id q.head
  let s := putField (putField s (out + 4) 2 c.len cause) (out + 6) 2 c.id cause
  let s := putField (putField s (out + 8) 4 md.hash.toNat cause) (out + 12) 2 0 cause
  let s := putField (putField s (out + 14) 1 md.offset.toNat cause) (out + 15) 1 md.reserved.toNat cause
  let status := (md.status.toNat &&& 0xfeffffff) + phase q.head q.depth * 0x1000000
  let s := putField s out 4 status cause
  withQueue s false { q with head := q.head + 1 }

/-- RX buffer DMA is live whenever the RX SQ is created and posted, even before RSS setup
or after wrong-order `DESTROY_CQ`. -/
private def liveRx (cfg : Config) (d : Device) (q : IoQueue) : Bool :=
  match q.sqBase with
  | none => false
  | some sqBase =>
    !d.resetting && q.head < q.posted && q.posted ≤ q.head + q.depth &&
      ringValid cfg sqBase q.depth 16 && (!q.cqLive || ringValid cfg q.cqBase q.depth 16)

private def finishRx (s : Step cfg r) (i : Input) : Step cfg r :=
  match s.nic.ctrl.pendingRx, s.nic.rx with
  | some c, some q =>
    let m := s.nic.ctrl
    if i.rxReady && q.cqLive && liveRx cfg s.nic q && c.producer == q.head &&
        c.position < q.posted && c.len > 0 &&
        !m.rxPool.any (fun p => p.1 == c.position || field ⟨p.2⟩ 4 2 == c.id) then
      let t := withCtrl s { m with
        pendingRx := m.rxBacklog.head?, rxBacklog := m.rxBacklog.drop 1 }
      writeRxCq t q c
    else s
  | _, _ => s

def completeTx (s : Step cfg r) (ready : Bool) : Step cfg r :=
  let m := s.nic.ctrl
  match m.txPending with
  | [] => s
  | id :: ids =>
    let cqLive := (s.nic.tx.map (·.cqLive)).getD true
    let cqBase := (s.nic.tx.map (·.cqBase)).getD m.txCqBase
    let depth := (s.nic.tx.map (·.depth)).getD m.txDepth
    if ready && cqLive && ringValid cfg cqBase depth 8 then
      let out := ringEntry cqBase depth 8 m.txCompleted
      let cause := DmaCause.txCq id m.txCompleted s.nic.txFenced
      let t := putField (putField s out 2 id cause) (out + 2) 1 0 cause
      let t := putField t (out + 4) 4 0 cause
      let t := putByte t (out + 3) (phase m.txCompleted depth).toUInt8 cause
      withCtrl t { m with txPending := ids, txCompleted := m.txCompleted + 1 }
    else s

def serviceTx (s : Step cfg r) (i : Input) : Step cfg r :=
  let t := match s.nic.ctrl.txTail with
    | none => s
    | some tail =>
      if i.txFetchReady then
        ioNotify (withCtrl s { s.nic.ctrl with txTail := none }) true tail
      else s
  completeTx t i.txReady

def barEvents (cfg : Config) (ram : Ram) : List MmioWriteEvent :=
  triggers.filterMap (capture cfg ram)

def regCurrent (s : Step cfg r) (off : Nat) : Bool :=
  regWord cfg s.ram off 4 == readReg s off

def beginStep (cfg : Config) (nic : Device) (ram : Ram) : Step cfg ram :=
  start cfg nic ram

def prepareService (cfg : Config) (nic : Device) (ram : Ram)
    (input : Input) (events : List MmioWriteEvent) : Step cfg ram :=
  let s := events.foldl handle (beginStep cfg nic ram)
  let s := finishRx (serviceControl s input) input
  [Reg.ver, Reg.ctrlVer, Reg.caps, Reg.devSts, Reg.acqTail].foldl (init := s) fun t off =>
    if regCurrent t off then t else setReg t off (readReg t off)

def applyBar0Writes (cfg : Config) (nic : Device) (ram : Ram)
    (input : Input := {}) : Step cfg ram :=
  let events := barEvents cfg ram
  let s := prepareService cfg nic ram input events
  let s := serviceTx s input
  { s with mmioWrites := events, txFrames := s.txFrames.reverse }

private structure RxPost where
  index    : Nat
  position : Nat
  id       : Nat
  addr     : Nat
  bufLen   : Nat

private def selectPost (cfg : Config) (d : Device) (q : IoQueue) (rank : Nat) :
    Option RxPost := do
  let m := d.ctrl
  guard (liveRx cfg d q)
  let index := rank % m.rxPool.length
  let (pos, data) ← m.rxPool[index]?
  let desc := ByteArray.mk data
  guard (pos < q.posted && desc.size == 16)
  let bufLen := field desc 0 2
  let id := field desc 4 2
  let addr := field desc 8 6
  guard (field desc 3 1 == 0x3c + phase pos q.depth && bufLen > 0)
  guard (!(m.pendingRx.toList ++ m.rxBacklog).any (fun c => c.id == id || c.position == pos))
  return ⟨index, pos, id, addr, bufLen⟩

def writeRxBuffer (s : Step cfg r) (w : RxWrite) : Step cfg r := Id.run do
  if w.bytes.size == 0 then return s
  let some q := s.nic.rx | return s
  let some p := selectPost cfg s.nic q w.rank | return s
  if w.offset + w.bytes.size > p.bufLen then return s
  return putBytes s (p.addr + w.offset) w.bytes (.bufferOnly p.position p.id)

private def receivePart (s : Step cfg r) (frame : ByteArray) (first : Nat)
    (part : RxPart) (delay : Bool) : Option (Step cfg r) := do
  let q ← s.nic.rx
  let p ← selectPost cfg s.nic q part.rank
  let offset := part.metadata.offset.toNat
  guard (part.len > 0 && first + part.len ≤ frame.size && offset + part.len ≤ p.bufLen)
  let m := s.nic.ctrl
  let producer := q.head + m.pendingRx.toList.length + m.rxBacklog.length
  guard (producer < q.posted)
  let c : RxCompletion :=
    { id := p.id, len := part.len, metadata := part.metadata, position := p.position, first, producer }
  let data := frame.extract first (first + part.len)
  let t := putBytes s (p.addr + offset) data (.payload p.position p.id)
  let m := { m with rxPool := m.rxPool.eraseIdx p.index }
  if !q.cqLive then return withCtrl t m
  if m.pendingRx.isSome then
    return withCtrl t { m with rxBacklog := m.rxBacklog ++ [c] }
  if delay then return withCtrl t { m with pendingRx := some c }
  return writeRxCq (withCtrl t m) q c

private def receiveParts (s : Step cfg r) (frame : ByteArray) (parts : List RxPart)
    (delay : Bool) : Option (Step cfg r) := do
  guard (2 ≤ parts.length && parts.length ≤ s.nic.ctrl.rxPool.length)
  let mut t := s
  let mut first := 0
  for part in parts do
    let last := first + part.len
    let flags := (if first == 0 then 0x04000000 else 0) + (if last == frame.size then 0x08000000 else 0)
    guard (part.metadata.status.toNat &&& 0x0c000000 == flags)
    t ← receivePart t frame first part delay
    first := last
  guard (first == frame.size)
  return t

private def receive (input : Input) (s : Step cfg r) (frame : ByteArray) :
    Option (Step cfg r) := do
  guard (!s.nic.resetting && frame.size > 0 && frame.size < 65536)
  match input.rxAction frame with
  | .ignore => return s
  | .bufferOnly first count =>
    guard (count > 0 && first + count ≤ frame.size)
    return writeRxBuffer s ⟨input.rxChoice frame, first, frame.extract first (first + count)⟩
  | .deliver =>
    let part : RxPart := ⟨input.rxChoice frame, frame.size, input.rxMetadata frame⟩
    let t ← receivePart s frame 0 part input.splitRx
    return { t with rxFrames := [frame] }
  | .fragments parts =>
    let t ← receiveParts s frame parts input.splitRx
    return { t with rxFrames := [frame] }

def deliverAsyncRx (cfg : Config) (nic : Device) (ram : Ram) (frame : Option ByteArray)
    (input : Input := {}) : Step cfg ram :=
  let s := input.rxWrites.foldl writeRxBuffer (start cfg nic ram)
  match frame with
  | none => s
  | some f => (receive input s f).getD s

def deviceJournal (cfg : Config) (d : Device) (ram : Ram) (frame : Option ByteArray)
    (u : Input) : List DmaWrite :=
  let io := applyBar0Writes cfg d ram u
  let rx := deliverAsyncRx cfg io.nic io.ram frame u
  io.journal ++ rx.journal

theorem deviceJournal_replays (cfg : Config) (d : Device) (ram : Ram)
    (frame : Option ByteArray) (u : Input) :
    (deliverAsyncRx cfg (applyBar0Writes cfg d ram u).nic
        (applyBar0Writes cfg d ram u).ram frame u).ram =
      replayWrites ram (deviceJournal cfg d ram frame u) := by
  have h1 := (applyBar0Writes cfg d ram u).replayed
  have h2 := (deliverAsyncRx cfg (applyBar0Writes cfg d ram u).nic
    (applyBar0Writes cfg d ram u).ram frame u).replayed
  simp only [deviceJournal, Step.journal, replayWrites, List.foldl_append] at h1 h2 ⊢
  rw [h1, h2]

private def Step.StoresIn (P : BitVec 64 → Prop) (s : Step cfg r) : Prop :=
  ∀ w ∈ s.journalRev, P w.addr

private theorem foldl_range_invariant {α : Type} (Q : α → Prop) (f : α → Nat → α) (n : Nat)
    (init : α) (h0 : Q init) (hstep : ∀ t i, i < n → Q t → Q (f t i)) :
    Q ((List.range n).foldl f init) := by
  have key : ∀ (l : List Nat) (t : α), (∀ i ∈ l, i < n) → Q t → Q (l.foldl f t) := by
    intro l
    induction l with
    | nil => intro t _ ht; exact ht
    | cons x xs ih =>
      intro t hl ht
      exact ih _ (fun i hi => hl i (List.mem_cons_of_mem _ hi))
        (hstep t x (hl x (List.mem_cons_self ..)) ht)
  exact key _ _ (fun i hi => List.mem_range.mp hi) h0

private theorem putByte_storesIn {P : BitVec 64 → Prop} {s : Step cfg r} (hs : s.StoresIn P)
    (pa : Nat) (b : UInt8) (cause : DmaCause) (hp : P (BitVec.ofNat 64 pa)) :
    (putByte s pa b cause).StoresIn P := by
  intro w hw
  simp only [putByte, List.mem_cons] at hw
  rcases hw with rfl | hw
  · exact hp
  · exact hs w hw

private theorem putField_storesIn {P : BitVec 64 → Prop} {s : Step cfg r} (hs : s.StoresIn P)
    (addr len val : Nat) (cause : DmaCause)
    (hp : ∀ i < len, P (BitVec.ofNat 64 (addr + i))) :
    (putField s addr len val cause).StoresIn P := by
  unfold putField
  exact foldl_range_invariant (fun t : Step cfg r => t.StoresIn P) _ len s hs
    (fun t i hi ht => putByte_storesIn ht _ _ _ (hp i hi))

private theorem bar0_contains (cfg : Config) (i : Nat) (hi : i < barSize) :
    cfg.bar0Range.contains (BitVec.ofNat 64 (cfg.mmioBase.toNat + i)) := by
  have hhole := cfg.inPciHole
  simp only [barSize, Layout.enaBarSize, Layout.enaBarLo, Layout.enaBarEnd] at hi hhole
  simp only [Config.bar0Range, Layout.PhysRange.contains, Layout.enaBarSize, BitVec.toNat_ofNat]
  omega

private theorem setReg_storesIn {s : Step cfg r} (hs : s.StoresIn cfg.bar0Range.contains)
    (off val : Nat) (hoff : off + 4 ≤ barSize) :
    (setReg s off val).StoresIn cfg.bar0Range.contains := by
  unfold setReg
  refine putField_storesIn hs _ 4 val .other (fun i hi => ?_)
  have := bar0_contains cfg (off + i) (by omega)
  simpa [Nat.add_assoc] using this

theorem initializeBar0_journal_in_bar0 (cfg : Config) (ram : Ram) :
    ∀ w ∈ (initializeBar0 cfg ram).journal, cfg.bar0Range.contains w.addr := by
  have hzero : ((List.range barSize).foldl (init := start cfg {} ram) fun t i =>
      putByte t (cfg.mmioBase.toNat + i) 0).StoresIn cfg.bar0Range.contains :=
    foldl_range_invariant (fun t : Step cfg ram => t.StoresIn cfg.bar0Range.contains) _ barSize _
      (fun w hw => by simp [start] at hw)
      (fun t i hi ht => putByte_storesIn ht _ _ _ (bar0_contains cfg i hi))
  have hall : (initializeBar0 cfg ram).StoresIn cfg.bar0Range.contains := by
    unfold initializeBar0
    simp only [triggers, List.foldl_cons, List.foldl_nil]
    iterate 10 refine setReg_storesIn ?_ _ _ (by decide)
    exact hzero
  intro w hw
  exact hall w (List.mem_reverse.mp hw)

theorem initializeBar0_preserves_outside (cfg : Config) (ram : Ram) (a : BitVec 64)
    (outsideBar : ¬ cfg.bar0Range.contains a) :
    (initializeBar0 cfg ram).ram[a]? = ram[a]? :=
  (initializeBar0 cfg ram).untouched a
    (fun w hw e => outsideBar (e ▸ initializeBar0_journal_in_bar0 cfg ram w hw))

end Kernel.Spec.Ena
