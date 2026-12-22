import Kernel.Proofs.RxPostParts
import Kernel.Proofs.RunIngressMemory

namespace Kernel.Proofs.Direct.RxPost
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Guarantees
open Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Statement
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {cfg : Ena.Config} {d : Ena.Device} {m : Ram} {frame : Option ByteArray}
  {i : Ena.Input} {wr : Ena.DmaWrite} {pos id : Nat}
  {P : Prop} {c : DmaCause} {a : Addr} {rx : Option IoQueue}

theorem tag (h : wr ∈ (Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg d m frame i).journal) :
    let out := Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg d m frame i
    Tag d (∃ f, frame = some f ∧ out.rxFrames = [f]) wr.cause :=
  ((async_seen cfg d m frame i).log wr (List.mem_reverse.mp h)).tag

theorem hasId (h : wr ∈ (Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg d m frame i).journal)
    (cause : wr.cause = .payload pos id ∨ wr.cause = .bufferOnly pos id) :
    d.rxPoolHasId id = true := by
  have src := tag h
  rcases cause with hc | hc <;> rw [hc] at src
  · cases src with
    | payload present _ => exact present
  · cases src with
    | scratch present => exact present

theorem origin (targets : Targets cfg d) (h : wr ∈ (Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg d m frame i).journal) :
    let out := Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg d m frame i
    Origin cfg d (∃ f, frame = some f ∧ out.rxFrames = [f]) out.nic.rx wr.cause wr.addr :=
  ((async_seen cfg d m frame i).log wr (List.mem_reverse.mp h)).origin targets

theorem Origin.buffer (h : Origin cfg d P rx c a)
    (cause : c = .payload pos id ∨ c = .bufferOnly pos id) :
    Published d pos id ∧ ∃ off < 2048,
      a = BitVec.ofNat 64 (cfg.dmaBase + 0x10000 + id * 2048 + off) := by
  rcases cause with rfl | rfl
  · cases h with
    | payload pub short _ => exact ⟨pub,_,short,rfl⟩
  · cases h with
    | scratch pub short => exact ⟨pub,_,short,rfl⟩

theorem write_posted {cfg : Ena.Config} {d : Ena.Device} {m : Ram} {frame : Option ByteArray}
    {i : Ena.Input} {wr : Ena.DmaWrite} (targets : Targets cfg d)
    (h : wr ∈ (Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg d m frame i).journal) {pos id : Nat}
    (cause : wr.cause = .payload pos id ∨ wr.cause = .bufferOnly pos id) :
    d.rxPoolHasId id = true ∧ id < 32 ∧
      ∃ off < 2048, wr.addr = BitVec.ofNat 64 (cfg.dmaBase + 0x10000 + id * 2048 + off) := by
  obtain ⟨pub,addr⟩ := (origin targets h).buffer cause
  exact ⟨pub.hasId,pub.posted.1,addr⟩

theorem payload_input (h : wr ∈ (Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg d m frame i).journal)
    (cause : wr.cause = .payload pos id) :
    ∃ f, frame = some f ∧ (Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg d m frame i).rxFrames = [f] := by
  have src := tag h
  rw [cause] at src
  cases src with
  | payload _ ok => exact ok

private theorem pinned (dma : cfg.dma = c6iMetalLayout.nicDma) : cfg.dmaBase = 0x1600000 := by
  rw [Ena.Config.dmaBase,dma]
  rfl

def Buffer (id : Nat) (a : Addr) : Prop :=
  id < 32 ∧ enaRxBufBase + 2048 * id ≤ a.toNat ∧ a.toNat < enaRxBufBase + 2048 * id + 2048

theorem Buffer.index (h : Buffer id a) : id = (a.toNat - enaRxBufBase) / 2048 := by
  unfold Buffer at h
  omega

theorem Buffer.of_offset (valid : id < 32) {off : Nat} (short : off < 2048)
    (atByte : a = BitVec.ofNat 64 (cfg.dmaBase + 0x10000 + id * 2048 + off))
    (dma : cfg.dma = c6iMetalLayout.nicDma) : Buffer id a := by
  unfold Buffer
  rw [atByte,pinned dma,addr_nat (by omega),show enaRxBufBase = 0x1610000 from rfl]
  omega

theorem Origin.receiveWrite {after : Ena.Device} (h : Origin cfg d P after.rx c a)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (v : UInt8) :
    Dma.receiveWrite d after ⟨c,a,v⟩ := by
  cases h with
  | scratch pub short | payload pub short _ =>
    exact ⟨pub.posted,(Buffer.of_offset pub.posted.1 short rfl dma).2⟩
  | completion pub short adv _ =>
    refine ⟨pub.posted.1,?_,adv,.inl pub.posted⟩
    dsimp only [Dma.within]
    rw [pinned dma,addr_nat (by omega),show enaRxCqBase = 0x1605000 from rfl]
    omega

theorem Origin.locate (h : Origin cfg d P rx c a) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (atByte : Buffer id a) :
    ∃ pos, Published d pos id ∧ (c = .payload pos id ∨ c = .bufferOnly pos id) := by
  cases h with
  | @scratch pos n off pub short =>
    have eq : n = id := (Buffer.of_offset pub.posted.1 short rfl dma).index.trans atByte.index.symm
    subst n
    exact ⟨pos,pub,.inr rfl⟩
  | @payload pos n off pub short _ =>
    have eq : n = id := (Buffer.of_offset pub.posted.1 short rfl dma).index.trans atByte.index.symm
    subst n
    exact ⟨pos,pub,.inl rfl⟩
  | completion pub short adv ok =>
    unfold Buffer at atByte
    rw [pinned dma,addr_nat (by omega),show enaRxBufBase = 0x1610000 from rfl] at atByte
    omega

theorem buffer_origin (targets : Targets cfg d)
    (h : wr ∈ (Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg d m frame i).journal)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (atByte : Buffer id wr.addr) :
    ∃ pos, Published d pos id ∧ (wr.cause = .payload pos id ∨ wr.cause = .bufferOnly pos id) :=
  (origin targets h).locate dma atByte

theorem buffer_posted (targets : Targets cfg d)
    (h : wr ∈ (Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg d m frame i).journal)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (atByte : Buffer id wr.addr) :
    d.rxPoolHasId id = true := by
  obtain ⟨_,pub,_⟩ := buffer_origin targets h dma atByte
  exact pub.hasId

theorem unposted_frame (targets : Targets cfg d)
    (dma : cfg.dma = c6iMetalLayout.nicDma)
    (free : ¬ d.rxPoolHasId id = true) (m : Ram) (frame : Option ByteArray) (i : Ena.Input) :
    Frame (Buffer id) m (Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg d m frame i).ram := by
  let out := Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg d m frame i
  have replay : Ena.replayWrites m out.journal = out.ram := out.replayed
  change Frame (Buffer id) m out.ram
  rw [← replay]
  intro a ha
  apply RunIngress.replay_miss
  intro w hw eq
  exact free (buffer_posted targets hw dma (eq.symm ▸ ha))

variable {e : PlatformEnv} {b : PlatformState} {t : BusCpu}

abbrev asyncStep (e : PlatformEnv) (b : PlatformState) (t : BusCpu) :=
  let io := b.nic.checkedAfterInstruction t.external.ram (e.nicInput b.stepNum)
  Kernel.Proofs.Checked.Ena.deliverAsyncRx b.nic.cfg io.nic.dev io.ram (e.rxFrames b.stepNum) (e.nicInput b.stepNum)

theorem journal_split (e : PlatformEnv) (b : PlatformState) (t : BusCpu) :
    (complete e b t).2.deviceJournal =
      (Kernel.Proofs.Checked.Ena.applyBar0Writes b.nic.cfg b.nic.dev t.external.ram (e.nicInput b.stepNum)).journal ++
      (asyncStep e b t).journal := rfl

theorem payload_step (mem : wr ∈ (asyncStep e b t).journal)
    (cause : wr.cause = .payload pos id) :
    ∃ f, e.rxFrames b.stepNum = some f ∧ (complete e b t).2.rxFrames = [f] :=
  payload_input mem cause

end Kernel.Proofs.Direct.RxPost
