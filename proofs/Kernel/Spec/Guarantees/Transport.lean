import Kernel.Spec.Guarantees.Tx
import Kernel.Spec.PageTable

set_option autoImplicit false

namespace Kernel.Spec.Guarantees
open X86.Machine Kernel.Spec.Layout Kernel.Spec.Elf Kernel.Spec.PacketFilter
open Kernel.Spec.Platform Kernel.Spec.PageTable Kernel.Spec.World Kernel.Spec.Execution
open Kernel.Spec.Statement

namespace Transport

def proc (lm : KernelLinkMap) (i : Fin 16) : BitVec 64 :=
  BitVec.ofNat 64 (lm.procTableBase + lm.procStride * i.val)

def procField (lm : KernelLinkMap) (s : PlatformState) (i : Fin 16) (off : Nat) : UInt32 :=
  ramReadU32 s.cpu.external (proc lm i + BitVec.ofNat 64 off)

/-- State 1 is `RUNNABLE` and 2 is `BLOCKED`. -/
def live (lm : KernelLinkMap) (s : PlatformState) (i : Fin 16) : Prop :=
  procField lm s i lm.procStateOff = 1 ∨ procField lm s i lm.procStateOff = 2

def active (s : PlatformState) (i : Fin 16) : Prop :=
  c6iMetalLayout.activeSlotOfCR3 s.cpu.CR3 = some i

def original (lm : KernelLinkMap) (s : TraceStates) (k : Nat) (i : Fin 16) : Prop :=
  i.val < 3 ∧ ∃ start ≤ k, FirstUser s start ∧ ∀ j, start ≤ j → j ≤ k →
    live lm (s j) i ∧
    procField lm (s j) i lm.procPidOff = (i.val + 1).toUInt32 ∧
    procField lm (s j) i lm.procUidOff = (i.val + 1).toUInt32 ∧
    procField lm (s j) i lm.procNetCapOff = (if i.val = 0 then 1 else 0) ∧
    procField lm (s j) i lm.procFsCapOff = (if i.val = 1 then 1 else 0) ∧
    procField lm (s j) i lm.procCanForkOff = (if i.val = 1 then 1 else 0)

def service (lm : KernelLinkMap) (s : TraceStates) (k : Nat) : Prop :=
  original lm s k 0 ∧ active (s k) 0 ∧
  ramReadU32 (s k).cpu.external lm.currentSlotAddr = 0

def entered (a : KernelArtifact) (s : TraceStates) (j : Nat) (i : Fin 16) : Prop :=
  (s j).cpu.CPL = 3 ∧ active (s j) i ∧ (s (j + 1)).cpu.CPL = 0 ∧
  (s (j + 1)).cpu.RIP = a.lstarRip ∧ active (s (j + 1)) i

def request (lm : KernelLinkMap) (a : KernelArtifact) (s : TraceStates) (j k nr : Nat) : Prop :=
  j < k ∧ entered a s j 0 ∧ service lm s j ∧ (regRax (s j).cpu).toNat = nr ∧
  ∀ t, j < t → t ≤ k → (s t).cpu.CPL = 0 ∧ service lm s t

/-- Only the service can send or receive raw packets (34, 35) or read the API token (36).
The first return to any other caller reports `-EPERM`. -/
def denial (lm : KernelLinkMap) (a : KernelArtifact) (s : TraceStates) (j : Nat)
    (covered : Nat → Prop) : Prop :=
  ∀ i, entered a s j i → ¬ service lm s j →
    ((regRax (s j).cpu = 34 ∨ regRax (s j).cpu = 35) ∨ regRax (s j).cpu = 36) →
    ∀ k, j < k → covered k → (s k).cpu.CPL = 3 → active (s k) i →
      procField lm (s k) i lm.procPidOff = procField lm (s j) i lm.procPidOff →
      (∀ t, j < t → t < k → (s t).cpu.CPL = 3 → ¬ active (s t) i) →
      regRax (s k).cpu = 0xffffffffffffffff#64

/-- One-based open-file indices. Slot 0 is the service, slot 1 tools and slot 2 the controller. -/
def endpoint (slot fd : Nat) : Nat :=
  match slot, fd with
  | 0, 0 => 1 | 0, 1 => 4 | 1, 0 => 5 | 1, 1 => 8
  | 2, 0 => 3 | 2, 1 => 2 | 2, 2 => 7 | 2, 3 => 6
  | _, _ => 0

def fdAddr (lm : KernelLinkMap) (i : Fin 16) (fd : Fin 32) : BitVec 64 :=
  proc lm i + BitVec.ofNat 64 (lm.procFdsOff + 4 * fd.val)

def pipeAddr (lm : KernelLinkMap) (p : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (lm.pipeTableBase + lm.pipeStride * p)

def openFileAddr (lm : KernelLinkMap) (n : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (lm.openFileTableBase + lm.openFileStride * n)

def initialTopology (lm : KernelLinkMap) (s : TraceStates) (k : Nat) : Prop :=
  let m := (s k).cpu.external
  service lm s k ∧ serviceStartPageMapped (s k) ∧
  (∀ i : Fin 16,
    if i.val < 3 then original lm s k i ∧ procField lm (s k) i lm.procStateOff = 1
    else procField lm (s k) i lm.procStateOff = 0) ∧
  (∀ (i : Fin 16) (fd : Fin 32), let n := endpoint i.val fd.val
    ramReadU32 m (fdAddr lm i fd) = (if n = 0 then 0 else (0x20000 + n).toUInt32)) ∧
  (∀ p : Fin 4, let b := pipeAddr lm p.val
    ramReadU32 m b = 1 ∧ ramReadU32 m (b + 4) = 1 ∧ ramReadU32 m (b + 8) = 1 ∧
    ramReadU32 m (b + 12) = 0 ∧ ramReadU32 m (b + 16) = 0) ∧
  (∀ n : Fin 8, let b := openFileAddr lm n.val
    ramReadU32 m b = 1 ∧ ramReadU32 m (b + 4) = (3 + n.val % 2).toUInt32 ∧
    ramReadU32 m (b + 8) = (n.val / 2).toUInt32 ∧
    ramReadU32 m (b + 12) = (n.val % 2).toUInt32 ∧
    ramReadU64 m (b + 16) = 0)

def bootPipe (lm : KernelLinkMap) (s : TraceStates) (k p : Nat) : Prop :=
  p < 4 ∧ ∃ j ≤ k, FirstUser s j ∧ ∀ t, j ≤ t → t ≤ k →
    ramReadU32 (s t).cpu.external (pipeAddr lm p) = 1

def notReplaced (lm : KernelLinkMap) (s : TraceStates) (k : Nat) (i : Fin 16) : Prop :=
  ∀ t < k, (s t).cpu.CPL = 0 → (s t).cpu.RIP = lm.execCloexecPc →
    regRdi (s t).cpu ≠ proc lm i

def holdsPipe (lm : KernelLinkMap) (m : Ram) (i : Fin 16) (p : Nat) : Prop :=
  ∃ fd : Fin 32,
    let n := (ramReadU16 m (fdAddr lm i fd)).toNat
    let o := openFileAddr lm (n - 1)
    n ≠ 0 ∧ (ramReadU32 m (o + 4) = 3 ∨ ramReadU32 m (o + 4) = 4) ∧
      (ramReadU32 m (o + 8)).toNat = p

/-- `0x20000` is `CLOEXEC`. -/
def pipeChannelTopology (lm : KernelLinkMap) (s : TraceStates) (k : Nat) : Prop :=
  let m := (s k).cpu.external
  (∀ i p, i ≠ 0 → live lm (s k) 0 → live lm (s k) i →
    holdsPipe lm m 0 p → holdsPipe lm m i p →
    i = 2 ∧ p < 2 ∧ bootPipe lm s k p) ∧
  ∀ i fd, live lm (s k) i →
    let f := fdAddr lm i fd
    let n := (ramReadU16 m f).toNat
    let o := openFileAddr lm (n - 1)
    let kind := (ramReadU32 m (o + 4)).toNat
    let p := (ramReadU32 m (o + 8)).toNat
    n ≠ 0 → n ≤ 128 ∧ ramReadU32 m o ≠ 0 ∧
    ((kind = 3 ∨ kind = 4) → bootPipe lm s k p →
      original lm s k i ∧ notReplaced lm s k i ∧
      (ramReadU32 m f &&& 0x20000) = 0x20000 ∧
      n = 2 * p + (kind - 3) + 1 ∧ ∃ j : Fin 32, endpoint i.val j.val = n)

def blockedRetry (lm : KernelLinkMap) (a : KernelArtifact) (s : TraceStates) (k : Nat) : Prop :=
  original lm s k 0 ∧ ∃ j d, j < d ∧ d ≤ k ∧ entered a s j 0 ∧ service lm s j ∧
    (s d).cpu.RIP = lm.blockedRetryPc ∧ regRdi (s d).cpu = proc lm 0 ∧
    (regRax (s j).cpu).toNat ∈ [0, 1, 2, 3, 30] ∧
    (∀ t, j < t → t ≤ k → (s t).cpu.CPL = 3 → ¬ active (s t) 0) ∧
    (∀ t, d ≤ t → t ≤ k → (s t).cpu.CPL = 0 ∧ active (s t) 0 ∧
      procField lm (s t) 0 lm.procStateOff = 2 ∧
      ramReadU64 (s t).cpu.external (proc lm 0 + BitVec.ofNat 64 lm.procSavedRaxOff) = regRax (s j).cpu ∧
      ramReadU64 (s t).cpu.external (proc lm 0 + BitVec.ofNat 64 lm.procSavedRdiOff) = regRdi (s j).cpu ∧
      ramReadU64 (s t).cpu.external (proc lm 0 + BitVec.ofNat 64 lm.procSavedRsiOff) = regRsi (s j).cpu ∧
      ramReadU64 (s t).cpu.external (proc lm 0 + BitVec.ofNat 64 lm.procSavedRdxOff) = regRdx (s j).cpu)

def protectedStep (env : PlatformEnv) (b : PlatformState) : Prop :=
  let region := c6iMetalLayout.slotRange 0
  (∀ p v, (p, v) ∈ storesAt env b → ¬ region.contains p) ∧
  (∀ c o, Platform.step env b = .next c o →
    AgreeOn region.contains c.cpu.external b.cpu.external) ∧
  ∀ m : Ram,
    SameBacking m b.cpu.external →
    AgreeOutside region.contains m b.cpu.external →
    StepResultAgreesOutside region.contains (Platform.step env b)
      (Platform.step env { b with cpu := { b.cpu with external := m } })

def submitted (b : PlatformState) (tail : Nat) : ByteArray :=
  let m := b.cpu.external
  let d := Tx.descriptorAtTail tail
  ramReadBytes m (ramReadU64 m (d + 8)) (ramReadU16 m d).toNat

def publication (lm : KernelLinkMap) (a : KernelArtifact) (w : InitialWorld)
    (s : TraceStates) (o : TraceEvents) (k : Nat) (e : Ena.MmioWriteEvent) : Prop :=
  let rank := Tx.publishedCount o k
  let tail := e.value.toNat
  let m := (s k).cpu.external
  let d := Tx.descriptorAtTail tail
  let f := submitted (s k) tail
  let id := (ramReadU32 m (d + 4)).toNat / 2 ^ 22
  Tx.txDoorbellWrites (o k) = [e] ∧ tail = (rank + 1) % 65536 ∧
  id = 0 ∧ (ramReadU32 m (d + 4)).toNat = id * 2 ^ 22 ∧
  ramReadU64 m (d + 8) = Tx.bufferAddr id ∧
  (ramReadU32 m d).toNat = 0x1c000000 + (1 - (rank / 256) % 2) * 2 ^ 24 + f.size ∧
  allowedEgressFrame (effectiveCfg a w.deviceMac) f = true ∧
  ∃ j, request lm a s j k 34 ∧ (regRsi (s j).cpu).toNat = f.size ∧
    (∀ t, j ≤ t → t < k → Tx.txDoorbellWrites (o t) = []) ∧
    Tx.TxChargeWindow lm s j k f.size ∧
    ∀ i : Fin f.size, userMappedByte (s j).cpu.external ((regRdi (s j).cpu).toNat + i.val) f[i.val]

def emissions (s : TraceStates) (o : TraceEvents) (n : Nat) : Prop :=
  let sent := prefixEvents (fun k => (o k).txFrames) n
  let published := prefixEvents (fun k =>
    (Tx.txDoorbellWrites (o k)).map fun e => submitted (s k) e.value.toNat) n
  sent.IsPrefix published

/-- 35 is `SYS_NET_RECV`. -/
def receiveCopy (lm : KernelLinkMap) (a : KernelArtifact) (s : TraceStates) (k : Nat)
    (stores : Nat → List (BitVec 64 × UInt8)) (covered : Nat → Prop) : Prop :=
  let c := (s k).cpu
  c.CPL = 0 → c.RIP = lm.rxCopyEntryPc →
    enaRxBufBase ≤ (regRdx c).toNat → (regRdx c).toNat < enaRxBufBase + enaRxBufPoolSize →
      ∃ j, request lm a s j k 35 ∧ regRdi c = proc lm 0 ∧ regRsi c = regRdi (s j).cpu ∧
        (regRcx c).toNat ≤ (regRsi (s j).cpu).toNat ∧
        (regRdx c).toNat + (regRcx c).toNat ≤ enaRxBufBase + enaRxBufPoolSize ∧
        ∀ t, k ≤ t → covered (t + 1) →
          (∀ r, k ≤ r → r ≤ t → (s r).cpu.CPL = 0 ∧ (regRsp (s r).cpu).toNat ≤ (regRsp c).toNat) →
          ∀ p v, (p, v) ∈ stores t → ∀ i, (c6iMetalLayout.slotRange i).contains p →
            i = 0 ∧ service lm s t ∧ ∃ off < (regRcx c).toNat,
              let va := (regRsi c).toNat + off
              userByteAddress c.external 0 va true p ∧
              p.toNat = (c6iMetalLayout.slotBase 0).toNat +
                (if va < hugeVaBase then va - USER_VA_BASE else userWindowSize + (va - hugeVaBase)) ∧
              PhysicalMemory.read c.external (BitVec.ofNat 64 ((regRdx c).toNat + off)) = some v

/-- Guards the whole 64 KiB TX staging pool, although the kernel uses only the single synchronous
buffer `id = 0` at `0x0162_0000`. -/
def ioStores (lm : KernelLinkMap) (a : KernelArtifact) (s : TraceStates) (k : Nat)
    (stores : List (BitVec 64 × UInt8)) : Prop :=
  ∀ p v, (p, v) ∈ stores →
    (enaTxSqBase ≤ p.toNat → p.toNat < enaTxSqBase + enaRingPageSize →
      ∃ j, request lm a s j k 34 ∧ Tx.TxChargeWindow lm s j k (regRsi (s j).cpu).toNat) ∧
    (enaTxBufBase ≤ p.toNat → p.toNat < enaTxBufBase + enaTxBufPoolSize →
      ∃ j, request lm a s j k 34) ∧
    (enaRxSqBase ≤ p.toNat → p.toNat < enaRxSqBase + enaRingPageSize →
      ∃ j, request lm a s j k 35)

def stepObligation (lm : KernelLinkMap) (art : KernelArtifact) (w : InitialWorld)
    (env : PlatformEnv) (s : TraceStates) (o : TraceEvents)
    (t : Nat → PlatformState) (stores : Nat → List (BitVec 64 × UInt8)) (k : Nat)
    (covered : Nat → Prop) : Prop :=
  (FirstUser s k → initialTopology lm s k) ∧
  Tx.txFramesCounterVal lm (s k) ≤ 1048576 ∧
  Tx.txBytesCounterVal lm (s k) ≤ 1073741824 ∧
  emissions s o k ∧
  receiveCopy lm art s k stores covered ∧
  ((s k).cpu.CPL = 3 →
    (∃ i, active (s k) i ∧ procField lm (s k) i lm.procStateOff = 1 ∧
      userMappingsConfined (s k) i ∧
      ramReadU32 (s k).cpu.external lm.currentSlotAddr = i.val.toUInt32) ∧
    (active (s k) 0 → service lm s k ∧ notReplaced lm s k 0) ∧
    pipeChannelTopology lm s k ∧
    (∀ i, live lm (s k) i → (i.val < 3 → original lm s k i) ∧
      (procField lm (s k) i lm.procNetCapOff ≠ 0 → i = 0 ∧ original lm s k 0))) ∧
  ((∃ j ≤ k, (s j).cpu.CPL = 3) →
    (service lm s k ∧ (s k).cpu.CPL = 3) ∨
    (∃ j nr, request lm art s j k nr) ∨ blockedRetry lm art s k ∨
    (GapIndependent env (t k) (c6iMetalLayout.slotRange 0).contains ∧
      (covered (k + 1) → protectedStep env (t k)))) ∧
  (covered (k + 1) →
    Tx.txFramesCounterVal lm (s k) ≤ Tx.txFramesCounterVal lm (s (k + 1)) ∧
    Tx.txBytesCounterVal lm (s k) ≤ Tx.txBytesCounterVal lm (s (k + 1)) ∧
    Tx.authority lm art w s o k covered ∧
    (∀ e ∈ Tx.txDoorbellWrites (o k), publication lm art w s o k e) ∧
    denial lm art s k covered ∧
    ((s k).cpu.CPL = 3 →
      Tx.txFramesCounterVal lm (s (k + 1)) = Tx.txFramesCounterVal lm (s k) ∧
      Tx.txBytesCounterVal lm (s (k + 1)) = Tx.txBytesCounterVal lm (s k) ∧
      CpuNicQuiet (o k) ∧ (o k).uartWrites = []) ∧
    ((∃ j ≤ k, (s j).cpu.CPL = 3) →
      ioStores lm art s k (stores k) ∧
      (∀ e ∈ (o k).mmioWrites, e.offset = Ena.Reg.rxSqDb →
        (s k).cpu.RIP = lm.rxDoorbellPc ∧ ∃ j, request lm art s j k 35)))

end Transport
open Transport

end Kernel.Spec.Guarantees
