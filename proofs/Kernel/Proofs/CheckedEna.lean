import Kernel.Proofs.CheckedEnaOpen

namespace Kernel.Spec.Ena

def Config.deviceWritable (cfg : Config) (a : BitVec 64) : Prop :=
  cfg.writable a

instance (cfg : Config) (a : BitVec 64) : Decidable (cfg.deviceWritable a) := by
  unfold Config.deviceWritable
  infer_instance

end Kernel.Spec.Ena

namespace Kernel.Proofs.Checked.Ena
open X86.Machine
open scoped Kernel.Proofs.Direct.Service
openSharedEnaInternals

export Kernel.Spec.Ena (barSize sentinel Config IoQueue RxMetadata RxPart RxAction RxWrite
  RxCompletion Input RxDescription ControllerState Device DmaCause DmaWrite replayWrites
  MmioWriteEvent triggers barEvents initializeBar0 DestroyCommand TxRequest TxOwed)

namespace Reg
export Kernel.Spec.Ena.Reg (ver ctrlVer caps aqBase aqCaps acqBase acqCaps aqDb acqTail aenqCaps aenqBase aenqHead intrMask devCtl devSts mmioRead mmioResp txSqDb rxSqDb)
end Reg

namespace Config
export Kernel.Spec.Ena.Config (dmaBase dmaEnd bar0Range inDma writable deviceWritable ver ctrlVer caps sqDb)
end Config

namespace Device
export Kernel.Spec.Ena.Device (ctrl resetting resetFinished adminHead tx rx txFenced nonHash rxPoolHasId owedDestroy)
end Device

namespace IoQueue
export Kernel.Spec.Ena.IoQueue (head posted)
end IoQueue

namespace RxCompletion
export Kernel.Spec.Ena.RxCompletion (nonHash id position len producer)
end RxCompletion

namespace RxMetadata
export Kernel.Spec.Ena.RxMetadata (nonHash)
end RxMetadata

namespace Input
export Kernel.Spec.Ena.Input (nonHashDescription)
end Input

namespace DmaCause
export Kernel.Spec.Ena.DmaCause (other txCq aenq rxCq payload bufferOnly)
end DmaCause

namespace DestroyCommand
export Kernel.Spec.Ena.DestroyCommand (sq cq index acqEntry)
end DestroyCommand

namespace ControllerState
export Kernel.Spec.Ena.ControllerState (pendingRx rxBacklog wedged txTail txPending txCompleted rxPool rss readRequest adminTail)
end ControllerState

structure Step (cfg : Config) (before : Ram) where
  nic        : Device
  ram        : Ram
  mmioWrites : List MmioWriteEvent := []
  txFrames   : List ByteArray := []
  rxFrames   : List ByteArray := []
  journalRev : List DmaWrite := []
  replayed   : replayWrites before journalRev.reverse = ram
  owned      : ∀ a, ¬ cfg.deviceWritable a → ram[a]? = before[a]?

def Step.journal (s : Step cfg r) : List DmaWrite := s.journalRev.reverse

private def start (cfg : Config) (nic : Device) (ram : Ram) : Step cfg ram :=
  { nic, ram, replayed := rfl, owned := fun _ _ => rfl }

private def putByte (s : Step cfg r) (pa : Nat) (b : UInt8)
    (cause : DmaCause := .other) : Step cfg r :=
  let k := BitVec.ofNat 64 pa
  if hk : cfg.deviceWritable k then
    { s with
      ram := s.ram.insert k b
      journalRev := ⟨cause, k, b⟩ :: s.journalRev
      replayed := by
        simp only [List.reverse_cons, replayWrites, List.foldl_append, List.foldl_cons,
          List.foldl_nil]
        exact congrArg (fun x : Ram => x.insert k b) s.replayed
      owned := by
        intro a ha
        have hne : k ≠ a := fun e => ha (e ▸ hk)
        simpa [Std.ExtHashMap.getElem?_insert, hne] using s.owned a ha }
  else s

private def putField (s : Step cfg r) (addr len val : Nat)
    (cause : DmaCause := .other) : Step cfg r :=
  (List.range len).foldl (init := s) fun t i =>
    putByte t (addr + i) ((val >>> (8 * i)).toUInt8) cause

private def putBytes (s : Step cfg r) (addr : Nat) (data : ByteArray)
    (cause : DmaCause := .other) : Step cfg r :=
  (List.range data.size).foldl (init := s) fun t i => putByte t (addr + i) data[i]! cause

private def setReg (s : Step cfg r) (off val : Nat) : Step cfg r :=
  putField s (cfg.mmioBase.toNat + off) 4 val

private def readReg (s : Step cfg r) (off : Nat) : Nat :=
  if off == Reg.ver then cfg.ver
  else if off == Reg.ctrlVer then cfg.ctrlVer
  else if off == Reg.caps then cfg.caps
  else if off == Reg.devSts then status s.nic
  else if off == Reg.acqTail then 0
  else regWord cfg s.ram off 4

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

private def readless (s : Step cfg r) (value : Nat) : Step cfg r :=
  let off := value / 65536
  let alignedOff := off - off % 4
  let addr := regWord cfg s.ram Reg.mmioResp 8
  if cfg.inDma addr 8 && readlessReadable alignedOff then
    let v := readReg s alignedOff
    let s := putField (putField s (addr + 4) 4 v) (addr + 2) 2 off
    putField s addr 2 (value % 65536)
  else s

private def ringValid (cfg : Config) (base depth stride : Nat) : Bool :=
  2 ≤ depth && depth ≤ 1024 && depth &&& (depth - 1) == 0 &&
  base % 4096 == 0 && cfg.inDma base (depth * stride)

private def withQueue (s : Step cfg r) (tx : Bool) (q : IoQueue) : Step cfg r :=
  { s with nic := if tx then { s.nic with tx := some q } else { s.nic with rx := some q } }

private def withCtrl (s : Step cfg r) (m : ControllerState) : Step cfg r :=
  { s with nic := { s.nic with ctrl := m } }

private def createCq (s : Step cfg r) (cmd : ByteArray) (out : Nat) : Step cfg r × Nat := Id.run do
  if !s.nic.ctrl.hostSet then return (s, 6)
  let words := field cmd 5 1
  let tx := words == 2
  let depth := field cmd 6 2
  let base := field cmd 12 8
  if field cmd 4 1 != 0 || (!tx && words != 4) || !ringShape cfg base depth (4 * words) then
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
     !ringShape cfg base depth 16 then return (s, 5)
  let some q := queue s.nic tx | return (s, 6)
  if !q.cqLive || cqIdx != q.cqId then return (s, 6)
  if q.sqBase.isSome then return (s, 6)
  if depth != q.depth then return (s, 5)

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

private def hostValid (cfg : Config) (ram : Ram) (addr : Nat) : Bool :=
  cfg.inDma addr 196 && (readBytes ram addr 196).isSome

private def rssValid (cfg : Config) (ram : Ram) (cmd : ByteArray) : Bool :=
  let base := field cmd 8 8
  field cmd 3 1 &&& 4 != 0 && field cmd 4 4 == 512 && cfg.inDma base 512 &&
    field cmd 24 4 == 7 && (readBytes ram base 512).isSome

private def putWords (s : Step cfg r) (addr : Nat) (ws : List Nat) : Step cfg r :=
  (ws.zipIdx).foldl (init := s) fun t (w, i) => putField t (addr + 4 * i) 4 w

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
  | 8 =>
    if !hdrZero then (s, 5)
    else match fid with
    | 1 =>
      let mac := cfg.mac
      let featLo := if m.hostSet then 0x14205df6 else 0x14205986
      let s := putField (putField s (out + 8) 4 1) (out + 12) 4 10
      let s := putField (putField s (out + 16) 4 featLo) (out + 20) 4 0x1f
      let s := putField (putField s (out + 24) 4 48) (out + 28) 4 64
      let s := putBytes s (out + 32) mac.toBytes
      (putField s (out + 40) 4 9216, 0)
    | 2 =>
      (putWords s (out + 8) [32, 1024, 32, 1024, 0, 0, 96, 0x000c0011], 0)
    | 4 =>
      (putWords s (out + 8) [32, 1024, 0x00010001, 0x00010005, 0x00020002, 0x00020002, 0, 0x02000003], 0)
    | 5 => (s, 0)
    | 6 => (s, 0)
    | 7 =>
      (putWords s (out + 8) [1, 32, 32, 32, 32, 1024, 1024, 2048, 2048, 96, 0x000c0011], 0)
    | 10 =>
      (putWords s (out + 8) [6, 2], 0)
    | 11 =>
      (putWords s (out + 8) [3, 7], 0)
    | 12 =>
      (putWords s (out + 8) [0x00070007, 0x00010007], 0)
    | 21 => (s, 0)
    | 26 =>
      (putWords s (out + 8) [0xff, m.groups], 0)
    | _ => (s, 3)
  | 9 =>
    if !hdrZero then (s, 5)
    else match fid with
    | 12 =>
      if rssValid cfg s.ram cmd then (withCtrl s { m with rss := true }, 0) else (s, 5)
    | 14 =>
      if a ≤ 9216 then (withCtrl s { m with mtu := a }, 0) else (s, 5)
    | 26 =>
      if a == 0 && b ≤ 0xff then
        (withCtrl s { m with aenqConfigured := true, groups := b, disabled := (b == 0) }, 0)
      else (s, 5)
    | 28 =>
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
  let s := putField s (out + 4) 60 0
  let corrupt := input.badCommandId
  let badFlags := input.badAdminFlags
  let wrongPhase := input.badAdminPhase
  let ext := input.adminExtended.toNat
  let uncertain := h ≥ 11 && (corrupt || badFlags || wrongPhase || ext != 0)
  let (s, code) := if input.adminError != 0 || uncertain then
    (s, input.adminError.toNat) else adminCommand s cmd out
  let id := (field cmd 0 2 + (if corrupt then 1 else 0)) % 4096
  let s := if code != 0 || corrupt || badFlags || wrongPhase || ext != 0 then
      withCtrl s { s.nic.ctrl with failed := true } else s
  let s := putField (putField s out 2 id) (out + 2) 1 code
  let s := if ext == 0 then s else putField s (out + 4) 2 ext
  let owner := if wrongPhase then 1 - phase h cdepth else phase h cdepth
  let s := putField (putField s (out + 6) 2 0) (out + 3) 1 (owner + if badFlags then 2 else 0)
  return { s with nic := { s.nic with adminHead := h + 1 } }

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

def _root_.Kernel.Spec.Ena.Device.checkedDestroyJournal (d : Device) (cfg : Config) (ram : Ram) (u : Input) :
    List DmaWrite :=
  match d.owedDestroy cfg ram with
  | none => []
  | some cmd =>
    if u.adminReady then
      let s := withCtrl (start cfg d ram) { d.ctrl with adminTail := none }
      (adminNotify u s (cmd.index + 1)).journal
    else []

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
         metaCtrl % 2 ^ 22 == 0 && field desc 14 2 == 0 && len > 0 && cfg.inDma addr len)
  let id := ((ctrl / 65536) % 64) * 1024 + metaCtrl / 2 ^ 22
  let frame ← readBytes ram addr len
  return (id, frame)

def _root_.Kernel.Spec.Ena.Device.checkedOwedTx (d : Device) (cfg : Config) (ram : Ram) : TxOwed := Id.run do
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
    if !ringValid cfg base q.depth 16 || !ringShape cfg q.cqBase q.depth 16 then return s
    let some published := (List.range' q.posted n).mapM (fun pos =>
      (readBytes s.ram (ringEntry base q.depth 16 pos) 16).map (fun desc => (pos, desc.data)))
      | return s
    let m := s.nic.ctrl
    let ids := (m.rxPool ++ published).map (fun p => field ⟨p.2⟩ 4 2)
    let pending := (m.pendingRx.toList ++ m.rxBacklog).map (·.id)
    if ¬ (ids ++ pending).Nodup then return s
    return withCtrl updated { m with rxPool := m.rxPool ++ published }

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

private def liveRx (cfg : Config) (d : Device) (q : IoQueue) : Bool :=
  match q.sqBase with
  | none => false
  | some sqBase =>
    !d.resetting && q.head < q.posted && q.posted ≤ q.head + q.depth &&
      ringShape cfg sqBase q.depth 16 && (!q.cqLive || ringValid cfg q.cqBase q.depth 16)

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

def _root_.Kernel.Spec.Ena.Device.checkedTxBeforeService (d : Device) (cfg : Config) (ram : Ram) (u : Input) : TxOwed :=
  let t := prepareService cfg d ram u (barEvents cfg ram)
  t.nic.checkedOwedTx cfg t.ram

def applyBar0Writes (cfg : Config) (nic : Device) (ram : Ram)
    (input : Input := {}) : Step cfg ram :=
  let events := barEvents cfg ram
  let s := prepareService cfg nic ram input events
  let s := serviceTx s input
  { s with mmioWrites := events, txFrames := s.txFrames.reverse }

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
  guard (field desc 3 1 == 0x3c + phase pos q.depth && bufLen > 0 && cfg.inDma addr bufLen)
  guard (!(m.pendingRx.toList ++ m.rxBacklog).any (fun c => c.id == id || c.position == pos))
  return RxPost.mk index pos id addr bufLen

def writeRxBuffer (s : Step cfg r) (w : RxWrite) : Step cfg r := Id.run do
  if w.bytes.size == 0 then return s
  let some q := s.nic.rx | return s
  let some p := selectPost cfg s.nic q w.rank | return s
  if w.offset + w.bytes.size > (RxPost.bufLen p) then return s
  return putBytes s ((RxPost.addr p) + w.offset) w.bytes (.bufferOnly (RxPost.position p) (RxPost.id p))

private def receivePart (s : Step cfg r) (frame : ByteArray) (first : Nat)
    (part : RxPart) (delay : Bool) : Option (Step cfg r) := do
  let q ← s.nic.rx
  let p ← selectPost cfg s.nic q part.rank
  let offset := part.metadata.offset.toNat
  guard (part.len > 0 && first + part.len ≤ frame.size && offset + part.len ≤ (RxPost.bufLen p))
  let m := s.nic.ctrl
  let producer := q.head + m.pendingRx.toList.length + m.rxBacklog.length
  guard (producer < q.posted)
  let c : RxCompletion :=
    { id := (RxPost.id p), len := part.len, metadata := part.metadata, position := (RxPost.position p), first, producer }
  let data := frame.extract first (first + part.len)
  let t := putBytes s ((RxPost.addr p) + offset) data (.payload (RxPost.position p) (RxPost.id p))
  let m := { m with rxPool := m.rxPool.eraseIdx (RxPost.index p) }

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

namespace Device
export Kernel.Spec.Ena.Device (checkedDestroyJournal checkedOwedTx checkedTxBeforeService)
end Device

end Kernel.Proofs.Checked.Ena
