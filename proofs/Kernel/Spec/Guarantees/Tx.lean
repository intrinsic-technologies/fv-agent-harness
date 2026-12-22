import Kernel.Spec.Guarantees.Common

namespace Kernel.Spec.Guarantees
open X86 X86.Machine Kernel.Spec.Layout Kernel.Spec.Elf Kernel.Spec.PacketFilter
open Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Execution
open Kernel.Spec.Statement

namespace Tx

def txDoorbellWrites (o : StepObs) : List Ena.MmioWriteEvent :=
  o.mmioWrites.filter fun e => e.offset == Ena.Reg.txSqDb

def publishedCount (o : TraceEvents) (k : Nat) : Nat :=
  prefixEventCount (fun t => txDoorbellWrites (o t)) k

def emittedCount (o : TraceEvents) (k : Nat) : Nat :=
  prefixEventCount (fun t => (o t).txFrames) k

def txFramesCounterVal (lm : KernelLinkMap) (b : PlatformState) : Nat :=
  (ramReadU64 b.cpu.external lm.txFramesCounter).toNat

def txBytesCounterVal (lm : KernelLinkMap) (b : PlatformState) : Nat :=
  (ramReadU64 b.cpu.external lm.txBytesCounter).toNat

def nicOffline (lm : KernelLinkMap) (b : PlatformState) : Prop :=
  ramReadU32 b.cpu.external lm.nicOnlineFlag = 0

/-- `p` is the publication rank before the increment. -/
def descriptorAtRank (p : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (enaTxSqBase + 16 * (p % 256))

/-- `tail` is the 16-bit doorbell value after the increment. -/
def descriptorAtTail (tail : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (enaTxSqBase + 16 * ((tail + 255) % 256))

theorem descriptorAtTail_succ_rank (p : Nat) :
    descriptorAtTail ((p + 1) % 65536) = descriptorAtRank p := by
  unfold descriptorAtTail descriptorAtRank
  have h : ((p + 1) % 65536 + 255) % 256 = p % 256 := by omega
  rw [h]

/-- The kernel uses only buffer `id = 0` (2 KiB at `0x0162_0000`); the hardware model keeps the
32-slot indexing over the 64 KiB pool. -/
def bufferAddr (id : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (enaTxBufBase + 2048 * id)

def bufferRange (id : Nat) : PhysRange :=
  ⟨bufferAddr id, 2048⟩

def adminSqEntryAddr (h : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (enaAqBase + 64 * (h % 32))

def inServiceKernel (a : KernelArtifact) (b : PlatformState) : Prop :=
  b.cpu.CPL = 0 ∧ a.layout.activeSlotOfCR3 b.cpu.CR3 = some 0

def TxChargeAt (lm : KernelLinkMap) (s : TraceStates)
    (lo hi frameStep byteStep len : Nat) : Prop :=
  lo < frameStep ∧ frameStep < byteStep ∧ byteStep < hi ∧
  (s frameStep).cpu.CPL = 0 ∧ (s frameStep).cpu.RIP = lm.txChargeFramePc ∧
  (s byteStep).cpu.CPL = 0 ∧ (s byteStep).cpu.RIP = lm.txChargeBytePc ∧
  txFramesCounterVal lm (s (frameStep + 1)) = txFramesCounterVal lm (s frameStep) + 1 ∧
  txBytesCounterVal lm (s (byteStep + 1)) = txBytesCounterVal lm (s byteStep) + len ∧
  txFramesCounterVal lm (s hi) ≤ 1048576 ∧ txBytesCounterVal lm (s hi) ≤ 1073741824

def TxChargeWindow (lm : KernelLinkMap) (s : TraceStates) (lo hi len : Nat) : Prop :=
  ∃ frameStep byteStep, TxChargeAt lm s lo hi frameStep byteStep len

def validated (lm : KernelLinkMap) (a : KernelArtifact) (w : InitialWorld)
    (s : TraceStates) (o : TraceEvents) (j id : Nat) (f : ByteArray) : Prop :=
  allowedEgressFrame (effectiveCfg a w.deviceMac) f = true ∧
  ∃ call verdict frameStep byteStep : Nat,
    call < verdict ∧
    TxChargeAt lm s verdict j frameStep byteStep f.size ∧
    (s call).cpu.RIP = lm.txFilterCallPc ∧
    regRdi (s call).cpu = lm.adoptedFilterAddr ∧
    regRsi (s call).cpu = bufferAddr id ∧
    (regRdx (s call).cpu).toNat = f.size ∧
    (s verdict).cpu.RIP = lm.txFilterVerdictPc ∧
    regRax (s verdict).cpu ≠ 0 ∧
    txFramesCounterVal lm (s j) = txFramesCounterVal lm (s (frameStep + 1)) ∧
    txBytesCounterVal lm (s j) = txBytesCounterVal lm (s (byteStep + 1)) ∧
    ∀ t, call ≤ t → t ≤ j →
      inServiceKernel a (s t) ∧
      (t < j → txDoorbellWrites (o t) = []) ∧
      ∀ i : Fin f.size,
        PhysicalMemory.read (s t).cpu.external (bufferAddr id + BitVec.ofNat 64 i.val) = some f[i.val]

def publication (lm : KernelLinkMap) (a : KernelArtifact) (w : InitialWorld)
    (s : TraceStates) (o : TraceEvents) (j p id : Nat) (f : ByteArray) : Prop :=
  let m := (s j).cpu.external
  let d := descriptorAtRank p
  inServiceKernel a (s j) ∧
  (s j).cpu.RIP = lm.txDoorbellPc ∧
  ¬ nicOffline lm (s j) ∧
  p = publishedCount o j ∧
  txDoorbellWrites (o j) = [⟨Ena.Reg.txSqDb, ((p + 1) % 65536).toUInt32⟩] ∧
  id = 0 ∧ f.size ≤ 1514 ∧
  (ramReadU32 m d).toNat = 0x1c000000 + (1 - (p / 256) % 2) * 2 ^ 24 + f.size ∧
  (ramReadU32 m (d + 4)).toNat = id * 2 ^ 22 ∧
  ramReadU64 m (d + 8) = bufferAddr id ∧
  validated lm a w s o j id f

/-- `h = 11` is the SQ destroy and `h = 12` the CQ destroy. -/
def destroyCommand (lm : KernelLinkMap) (s : TraceStates) (o : TraceEvents) (r h : Nat) : Prop :=
  let m := (s r).cpu.external
  let aq := BitVec.ofNat 64 (enaAqBase + h * 64)
  (s r).cpu.CPL = 0 ∧
  (s r).cpu.RIP = lm.adminDoorbellPc ∧
  nicOffline lm (s r) ∧
  (⟨Ena.Reg.aqDb, (h + 1).toUInt32⟩ : Ena.MmioWriteEvent) ∈ (o r).mmioWrites ∧
  ((h = 11 ∧ ramReadU64 m aq = 0x002000000102000b) ∨
   (h = 12 ∧ ramReadU64 m aq = 0x0104000c ∧ (s r).nic.dev.ctrl.txSqDestroyed = true)) ∧
  ∀ i : Fin 56, PhysicalMemory.read m (aq + 8 + BitVec.ofNat 64 i.val) = some 0

def liveSq (atPublish now : PlatformState) (p : Nat) : Prop :=
  let m := atPublish.cpu.external
  let cfg := now.nic.cfg
  let d := now.nic.dev
  ∃ q id f,
    d.tx = some q ∧
    q.head = p ∧ q.sqBase = some enaTxSqBase ∧ d.ctrl.txSqDestroyed = false ∧
    d.ctrl.txTail = some ((p + 1) % 65536) ∧ d.ctrl.txPending = [] ∧
    ((d.adminHead = 11 ∧ d.ctrl.adminTail = some 12) ∨
     (d.adminHead = 12 ∧ d.ctrl.failed = true)) ∧
    cfg.dma = c6iMetalLayout.nicDma ∧ q.depth = 256 ∧
    d.owedTx cfg now.cpu.external = .unfetched ⟨p, id⟩ f ∧
    (ramReadU32 m (descriptorAtRank p)).toNat = 0x1c000000 + (1 - (p / 256) % 2) * 2 ^ 24 + f.size ∧
    (ramReadU32 m (descriptorAtRank p + 4)).toNat = id * 2 ^ 22 ∧
    ∀ i : Fin f.size,
      PhysicalMemory.read m (bufferAddr id + BitVec.ofNat 64 i.val) = some f[i.val]

def owed (lm : KernelLinkMap) (s : TraceStates) (o : TraceEvents) (j k p : Nat) : Prop :=
  j < k ∧ nicOffline lm (s k) ∧ publishedCount o k = p + 1 ∧ emittedCount o k = p ∧
  (∃ r, j < r ∧ r < k ∧ destroyCommand lm s o r 11) ∧ liveSq (s j) (s k) p

def quarantine (lm : KernelLinkMap) (s : TraceStates) (o : TraceEvents) (j id : Nat)
    (covered : Nat → Prop) : Prop :=
  ∀ t, j ≤ t → covered (t + 1) → publishedCount o t = publishedCount o j + 1 → nicOffline lm (s t) →
    nicOffline lm (s (t + 1)) ∧ txDoorbellWrites (o t) = [] ∧
    AgreeOn (bufferRange id).contains (s (t + 1)).cpu.external (s t).cpu.external

def authority (lm : KernelLinkMap) (a : KernelArtifact) (w : InitialWorld)
    (s : TraceStates) (o : TraceEvents) (k : Nat) (covered : Nat → Prop) : Prop :=
  (txDoorbellWrites (o k) ≠ [] →
    ∃ p id f, publication lm a w s o k p id f ∧ quarantine lm s o k id covered) ∧
  ((o k).txFrames ≠ [] →
    ∃ j p id f, j ≤ k ∧ publication lm a w s o j p id f ∧ p = emittedCount o k ∧
      (o k).txFrames = [f] ∧
      (∀ t, j ≤ t → t ≤ k → ∀ i : Fin f.size,
        PhysicalMemory.read (s t).cpu.external (bufferAddr id + BitVec.ofNat 64 i.val) = some f[i.val]) ∧
      ((s k).cpu.CPL = 3 → owed lm s o j k p))

def preserveOwed (lm : KernelLinkMap) (a : KernelArtifact) (w : InitialWorld)
    (s : TraceStates) (o : TraceEvents) (k : Nat) (other : Ram) : Prop :=
  ∀ j p id f, owed lm s o j k p → publication lm a w s o j p id f →
    ∀ pa : BitVec 64,
      ((⟨descriptorAtRank p, 16⟩ : PhysRange).contains pa ∨
       (⟨bufferAddr id, f.size⟩ : PhysRange).contains pa) →
      PhysicalMemory.read other pa = PhysicalMemory.read (s k).cpu.external pa

def owedDestroyAt (lm : KernelLinkMap) (s : TraceStates) (o : TraceEvents)
    (k : Nat) (cmd : Ena.DestroyCommand) : Prop :=
  let b := s k
  let d := b.nic.dev
  nicOffline lm b ∧
  (∃ r < k, destroyCommand lm s o r cmd.index) ∧
  d.adminHead = cmd.index ∧
  d.ctrl.adminTail = some (cmd.index + 1) ∧
  d.owedDestroy b.nic.cfg b.cpu.external = some cmd

/-- Needed because ENA services a pending `DESTROY_SQ` or `DESTROY_CQ` command before TX fetch,
writing ACQ and canceling an unfetched TX. -/
def preserveOwedDestroy (lm : KernelLinkMap) (s : TraceStates) (o : TraceEvents)
    (k : Nat) (other : Ram) : Prop :=
  ∀ cmd : Ena.DestroyCommand, owedDestroyAt lm s o k cmd →
    AgreeOn (⟨adminSqEntryAddr cmd.index, 64⟩ : PhysRange).contains
      other (s k).cpu.external

end Tx

end Kernel.Spec.Guarantees
