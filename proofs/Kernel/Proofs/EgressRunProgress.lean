import Kernel.Proofs.EgressRunPost
import Kernel.Proofs.EgressRunCqService

namespace Kernel.Proofs.Direct.EgressRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Spec.Execution
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {cfg : Ena.Config} {m : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m} {d z : Ena.Device}
  {p n : Nat} {f : ByteArray} {q : IoQueue}

structure Awaiting (d : Ena.Device) (p : Nat) : Prop where
  queue : ∃ q, d.tx = some q ∧ q.sqBase = some enaTxSqBase ∧ q.cqBase = enaTxCqBase ∧
    q.depth = 256 ∧ q.head = p+1 ∧ q.cqLive = true
  enabled : d.ctrl.txSqDestroyed = false
  tail : d.ctrl.txTail = none
  pending : d.ctrl.txPending = [0]
  completed : d.ctrl.txCompleted = p

theorem ReadyToFetch.advanced (h : ReadyToFetch d p) (tx : d.tx = some q) :
    Awaiting (advanceHead d q) p := by
  obtain ⟨u,eq,sq,cq,depth,head,live⟩ := h.queue
  obtain rfl := Option.some.inj (eq.symm.trans tx)
  exact ⟨⟨_,rfl,sq,cq,depth,congrArg Nat.succ head,live⟩,h.enabled,rfl,rfl,h.completed⟩

theorem Awaiting.view (h : Awaiting d p) (same : txView z = txView d) : Awaiting z p := by
  have keep : Awaiting (txView d) p := ⟨h.queue,h.enabled,h.tail,h.pending,h.completed⟩
  rw [← same] at keep
  exact ⟨keep.queue,keep.enabled,keep.tail,keep.pending,keep.completed⟩

inductive OnTx (d : Ena.Device) (p : Nat) : Nat → Prop
  | queued (ready : ReadyToFetch d p) : OnTx d p p
  | pending (ack : Awaiting d p) : OnTx d p (p+1)
  | done (slot : TxSlot d (p+1)) : OnTx d p (p+1)

theorem Awaiting.ack (h : Awaiting d p) (step : Acknowledging d z) :
    OnTx z p (p+1) := by
  rcases step with rfl | rfl
  · exact .pending h
  · exact .done ⟨h.queue,h.enabled,h.tail,rfl,congrArg Nat.succ h.completed⟩

theorem OnTx.view (h : OnTx d p n) (same : txView z = txView d) : OnTx z p n := by
  cases h with
  | queued ready => exact .queued (ready.view same)
  | pending ack => exact .pending (ack.view same)
  | done slot => exact .done (slot.view same)

theorem OnTx.request (h : OnTx d p n) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (wire : WireAt m p f) : DriverRequest (d.checkedOwedTx cfg m) := by
  cases h with
  | queued ready => exact .submitted ready dma wire
  | pending ack => exact .pending ack.tail ack.pending
  | done slot => exact .idle slot.tail slot.pending

theorem OnTx.readsTx (h : OnTx d p n) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (wire : WireAt m p f) : ReadsTx cfg d m := by
  cases h with
  | queued ready => exact ready.readsTx dma wire
  | pending ack => exact .pending ack.tail ack.pending (by decide)
  | done slot => exact .idle slot.tail slot.pending

theorem OnTx.bounds (h : OnTx d p n) :
    p ≤ d.ctrl.txCompleted ∧ d.ctrl.txCompleted ≤ p+1 := by
  cases h with
  | queued ready => rw [ready.completed]; omega
  | pending ack => rw [ack.completed]; omega
  | done slot => rw [slot.completed]; omega

theorem OnTx.finished (h : OnTx d p n) (count : d.ctrl.txCompleted = p+1) :
    n = p+1 ∧ TxSlot d (p+1) := by
  cases h with
  | queued ready => rw [ready.completed] at count; omega
  | pending ack => rw [ack.completed] at count; omega
  | done slot => exact ⟨rfl,slot⟩

def Emission (n p : Nat) (f : ByteArray) (frames : List ByteArray) : Prop :=
  frames ≠ [] → n = p ∧ frames = [f]

theorem OnTx.transmit (h : OnTx s.nic p n) (i : Ena.Input)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (wire : WireAt s.ram p f)
    (initial : s.txFrames = []) :
    let out := serviceTx s i
    OnTx out.nic p (n + out.txFrames.reverse.length) ∧
      Emission n p f out.txFrames.reverse := by
  dsimp only
  cases h with
  | queued ready =>
    cases go : i.txFetchReady with
    | false =>
      rw [ready.defer go,initial]
      exact ⟨.queued ready,fun ne => (ne rfl).elim⟩
    | true =>
      obtain ⟨emitted,q,tx,_,ack⟩ := ready.send dma wire go
      rw [emitted,initial]
      exact ⟨(ready.advanced tx).ack ack,fun _ => ⟨rfl,rfl⟩⟩
  | pending ack =>
    obtain ⟨empty,post⟩ := pending_service i dma ack.tail ack.pending
    rw [empty,initial]
    exact ⟨ack.ack post,fun ne => (ne rfl).elim⟩
  | done slot =>
    rw [idle_service i slot.tail slot.pending,initial]
    exact ⟨.done slot,fun ne => (ne rfl).elim⟩

theorem OnTx.retire {e : PlatformEnv} {a : PlatformState} {t : BusCpu}
    (h : OnTx (prepared a.nic.cfg a.nic.dev t.external.ram (e.nicInput a.stepNum)).nic p n)
    (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma) (wire : WireAt t.external.ram p f)
    (keep : Frame DmaRun.InputByte t.external.ram
      (prepared a.nic.cfg a.nic.dev t.external.ram (e.nicInput a.stepNum)).ram) :
    let out := Direct.complete e a t
    OnTx out.1.nic.dev p (n + out.2.txFrames.length) ∧ Emission n p f out.2.txFrames := by
  let i := e.nicInput a.stepNum
  let stage := prepared a.nic.cfg a.nic.dev t.external.ram i
  let io := applyBar0Writes a.nic.cfg a.nic.dev t.external.ram i
  obtain ⟨post,sent⟩ := h.transmit i dma (wire.during stage keep) (prepare_frames ..)
  have onBus : OnTx io.nic p (n + io.txFrames.length) := post
  have async := DmaRun.async_frame a.nic.cfg io.nic io.ram (e.rxFrames a.stepNum) i
  exact ⟨onBus.view (rx_view async),sent⟩

end Kernel.Proofs.Direct.EgressRun
