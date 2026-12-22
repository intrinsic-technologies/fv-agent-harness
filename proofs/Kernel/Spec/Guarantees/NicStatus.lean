import Kernel.Spec.Guarantees.Common
import Kernel.Spec.Guarantees.Dma

namespace Kernel.Spec.Guarantees.Definitions
open X86 X86.Machine Kernel.Spec.Layout Kernel.Spec.Elf Kernel.Spec.PacketFilter
open Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Execution
open Kernel.Spec.Statement Kernel.Spec.Guarantees

/-- `adminHead = 11`: all 11 bring-up admin commands (`0..10`) succeeded. `rx.posted = 32`
counts cumulative initial RX posts, not 32 currently free buffers. -/
def Online (s : PlatformState) : Prop :=
  ramReadU32 s.cpu.external KernelLinkMap.pinned.nicOnlineFlag = 1 ∧
  ∃ tx rx,
    s.nic.dev.tx = some tx ∧ s.nic.dev.rx = some rx ∧
    tx.sqBase.isSome ∧ rx.sqBase.isSome ∧ rx.posted = 32 ∧
    s.nic.dev.adminHead = 11 ∧
    s.nic.dev.ctrl.rss = true ∧
    s.nic.dev.ctrl.disabled = true ∧ s.nic.dev.ctrl.groups = 0 ∧
    ((s.nic.dev.ctrl.credits = s.nic.dev.ctrl.produced + 16 ∧ s.nic.dev.ctrl.link = true) ∨
     (s.nic.dev.ctrl.produced + s.nic.dev.ctrl.pendingEvents.length ≤ s.nic.dev.ctrl.credits ∧
      s.nic.dev.ctrl.credits < s.nic.dev.ctrl.produced + 16)) ∧
    s.nic.dev.ctrl.failed = false

/-- A link-up AENQ event has `group = 0`, `flags = phase` and `data[0] & 1 = 1`. The driver's
local `link.up` is at `-0x2c(%rbp)`. -/
def ObservedLinkUp (state : TraceStates) (obs : TraceEvents) (k : Nat) : Prop :=
  let lm := KernelLinkMap.pinned
  ∃ tDisable tUp tConsume tAck tSample tBranch tPublish : Nat,
    tDisable < tSample ∧ tUp < tConsume ∧ tConsume < tAck ∧ tAck < tSample ∧
    tSample < tBranch ∧ tBranch < tPublish ∧ tPublish < k ∧
    (state tDisable).nic.dev.ctrl.disabled = false ∧
    (state (tDisable + 1)).nic.dev.ctrl.disabled = true ∧
    (state (tDisable + 1)).nic.dev.ctrl.groups = 0 ∧
    (∀ t, tDisable < t → t ≤ k →
      (state t).nic.dev.ctrl.disabled = true ∧ (state t).nic.dev.ctrl.groups = 0) ∧
    (let pUp := (state tUp).nic.dev.ctrl.produced
     let dst := BitVec.ofNat 64 (enaAenqBase + 64 * (pUp % 16))
     (state (tUp + 1)).nic.dev.ctrl.produced = pUp + 1 ∧
     (state (tUp + 1)).nic.dev.ctrl.link = true ∧
     (Dma.aenqWrites (obs tUp).deviceJournal).map (fun x => x.addr.toNat) =
       Dma.aenqAddresses pUp ∧
     ramReadU16 (state (tUp + 1)).cpu.external dst = 0 ∧
     ramReadByte (state (tUp + 1)).cpu.external (dst + 4) =
       (1 - ((pUp / 16) % 2)).toUInt8 ∧
     (ramReadU32 (state (tUp + 1)).cpu.external (dst + 16) &&& 1) = 1 ∧
     pUp + 1 ≤ (state tSample).nic.dev.ctrl.produced ∧
     (state tConsume).cpu.CPL = 0 ∧
     (((state tConsume).cpu.RIP = lm.aenqLinkUpStore1Pc ∧
       (state (tConsume + 1)).cpu.RIP = lm.aenqLinkUpStore1NextPc ∧
       (regRbx (state tConsume).cpu).toNat = pUp) ∨
      ((state tConsume).cpu.RIP = lm.aenqLinkUpStore2Pc ∧
       (state (tConsume + 1)).cpu.RIP = lm.aenqLinkUpStore2NextPc ∧
       (regRax (state tConsume).cpu).toNat = pUp)) ∧
     regR15 (state tConsume).cpu = BitVec.ofNat 64 enaAenqBase ∧
     (regRdi (state tConsume).cpu).toNat = 64 * (pUp % 16) ∧
     regRdx (state tConsume).cpu = 1#64) ∧
    (state tAck).cpu.CPL = 0 ∧
    ((state tAck).cpu.RIP = lm.aenqAckWrite1Pc ∨ (state tAck).cpu.RIP = lm.aenqAckWrite2Pc) ∧
    (⟨Ena.Reg.aenqHead, ((state tSample).nic.dev.ctrl.produced + 16).toUInt32⟩ :
      Ena.MmioWriteEvent) ∈ (obs tAck).mmioWrites ∧
    (∀ t, tUp < t → t ≤ tSample → (state t).nic.dev.ctrl.link = true) ∧
    (state tSample).nic.dev.ctrl.failed = false ∧
    (state tSample).nic.dev.ctrl.credits = (state tSample).nic.dev.ctrl.produced + 16 ∧
    (let head := (state tSample).nic.dev.ctrl.produced
     let sampleAddr := BitVec.ofNat 64 (enaAenqBase + 64 * (head % 16)) + 4
     let sampleByte := ramReadByte (state tSample).cpu.external sampleAddr
     let upAddr := regRbp (state tSample).cpu - 0x2c#64
     (state tSample).cpu.CPL = 0 ∧
     (state tSample).cpu.RIP = lm.aenqSamplePc ∧
     (state (tSample + 1)).cpu.RIP = lm.aenqSampleNextPc ∧
     regR15 (state tSample).cpu = BitVec.ofNat 64 enaAenqBase ∧
     (regRax (state tSample).cpu).toNat = head ∧
     (regRcx (state tSample).cpu).toNat = 64 * (head % 16) ∧
     (sampleByte &&& 1) = ((head / 16) % 2).toUInt8 ∧
     (regRcx (state (tSample + 1)).cpu).toNat = sampleByte.toNat ∧
     (∀ off < 4, c6iMetalLayout.bootTables.contains (upAddr + BitVec.ofNat 64 off)) ∧
     ramReadU32 (state tSample).cpu.external upAddr = 1 ∧
     (state tBranch).cpu.CPL = 0 ∧
     (state tBranch).cpu.RIP = lm.aenqSampleBranchPc ∧
     (state (tBranch + 1)).cpu.RIP = lm.onlinePublishPc ∧
     (regRax (state tBranch).cpu).toNat = (head / 16) % 2 ∧
     (regRcx (state tBranch).cpu).toNat = (head / 16) % 2) ∧
    (state tPublish).cpu.CPL = 0 ∧
    (state tPublish).cpu.RIP = lm.onlinePublishPc ∧
    (state (tPublish + 1)).cpu.RIP = lm.onlinePublishNextPc ∧
    (∀ t ≤ tPublish, ramReadU32 (state t).cpu.external lm.nicOnlineFlag = 0) ∧
    ramReadU32 (state (tPublish + 1)).cpu.external lm.nicOnlineFlag = 1 ∧
    (((state k).nic.dev.ctrl.produced = (state tSample).nic.dev.ctrl.produced ∧
      (state k).nic.dev.ctrl.credits = (state k).nic.dev.ctrl.produced + 16 ∧
      (state k).nic.dev.ctrl.link = true) ∨
     (∃ pre drained,
       (state tSample).nic.dev.ctrl.produced < (state k).nic.dev.ctrl.produced ∧
       (state (tDisable + 1)).nic.dev.ctrl.pendingEvents =
         pre ++ (state tSample).nic.dev.ctrl.pendingEvents ∧
       (state tSample).nic.dev.ctrl.pendingEvents =
         drained ++ (state k).nic.dev.ctrl.pendingEvents ∧
       drained.length = (state k).nic.dev.ctrl.produced - (state tSample).nic.dev.ctrl.produced ∧
       (state k).nic.dev.ctrl.produced + (state k).nic.dev.ctrl.pendingEvents.length ≤
         (state k).nic.dev.ctrl.credits ∧
       (state k).nic.dev.ctrl.credits = (state tSample).nic.dev.ctrl.credits ∧
       ∀ t, tSample ≤ t → t < k →
         Dma.aenqWrites (obs t).deviceJournal = [] ∨
         (Dma.aenqWrites (obs t).deviceJournal).map (fun x => x.addr.toNat) =
           Dma.aenqAddresses (state t).nic.dev.ctrl.produced))

def PublishedStatus (state : TraceStates) (obs : TraceEvents) (k : Nat) (online : Bool) : Prop :=
  ramReadU32 (state k).cpu.external KernelLinkMap.pinned.nicOnlineFlag = (if online then 1 else 0) ∧
    (online = true ↔ (Online (state k) ∧ ObservedLinkUp state obs k))

/-- ACQ[1] is the `GET_FEATURE` device-attributes reply. -/
def ReportedMac (w : InitialWorld) (s : PlatformState) : Prop :=
  let p := BitVec.ofNat 64 (enaAcqBase + 64)
  s.nic.cfg.mac = w.deviceMac ∧
  s.nic.dev.adminHead = 2 ∧ s.nic.dev.ctrl.failed = false ∧
  ramReadU16 s.cpu.external p = 1 ∧ ramReadU16 s.cpu.external (p + 2) = 0x100 ∧
  ramReadBytes s.cpu.external (p + 32) 6 = w.deviceMac.toBytes

def nicActive (s : PlatformState) (obs : StepObs) : Prop :=
  ramReadU32 s.cpu.external KernelLinkMap.pinned.nicOnlineFlag ≠ 0 ∨
  obs.txFrames ≠ [] ∨ obs.rxFrames ≠ [] ∨
  (∃ e ∈ obs.mmioWrites, e.offset = Ena.Reg.txSqDb ∨ e.offset = Ena.Reg.rxSqDb) ∨
  s.nic.dev.tx.isSome ∨ s.nic.dev.rx.isSome

end Kernel.Spec.Guarantees.Definitions
