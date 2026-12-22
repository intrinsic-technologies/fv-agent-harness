import Kernel.Proofs.DmaRunTaggedWrites
import Kernel.Proofs.DmaRunTxCq

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Checked.Ena
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {cfg : Ena.Config} {m : Ram} {s t : Kernel.Proofs.Checked.Ena.Step cfg m} {d : Ena.Device}

def RxCqTarget (d : Ena.Device) : Prop :=
  ∀ c q, d.ctrl.pendingRx = some c → d.rx = some q →
    q.cqBase = enaRxCqBase ∧ q.depth = 256

theorem rx_cq_tagged (s : Kernel.Proofs.Checked.Ena.Step cfg m) (q : IoQueue) (c : RxCompletion)
    (base : q.cqBase = enaRxCqBase) (depth : q.depth = 256) :
    let a := enaRxCqBase + 16 * (q.head % 256)
    TaggedWrites s (writeRxCq s q c) (.rxCq c.position c.id q.head)
      (fun p => a ≤ p ∧ p < a + 16) := by
  let a := enaRxCqBase + 16 * (q.head % 256)
  have addr : ringEntry q.cqBase q.depth 16 q.head = a := by
    rw [base,depth,ringEntry,Nat.mul_comm]
  have bound : a + 16 ≤ 2^64 := by
    change 0x1605000 + 16 * (q.head % 256) + 16 ≤ 2^64
    omega
  change TaggedWrites _ _ _ (fun p => a ≤ p ∧ p < a + 16)
  dsimp only [writeRxCq]
  apply TaggedWrites.queue
  repeat' first
    | with_reducible apply TaggedWrites.field
    | with_reducible exact TaggedWrites.refl _
    | intro i h
    | omega

theorem rx_cq_writes (s : Kernel.Proofs.Checked.Ena.Step cfg m) (q : IoQueue) (c : RxCompletion)
    (base : q.cqBase = enaRxCqBase) (depth : q.depth = 256) :
    WritesIn s (writeRxCq s q c) (fun a => 0x1605000 ≤ a ∧ a < 0x1606000) := by
  apply (rx_cq_tagged s q c base depth).writes.mono
  intro p hp
  change 0x1605000 + 16 * (q.head % 256) ≤ p ∧ p < 0x1605000 + 16 * (q.head % 256) + 16 at hp
  omega

theorem deferred_writes (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) (layout : RxCqTarget s.nic) :
    WritesIn s (finishRx s i) (fun a => 0x1605000 ≤ a ∧ a < 0x1606000) := by
  simp only [finishRx]
  split
  · rename_i c q hc hq
    split
    · obtain ⟨base,depth⟩ := layout c q hc hq
      let t := withCtrl s {s.nic.ctrl with
        pendingRx := s.nic.ctrl.rxBacklog.head?, rxBacklog := s.nic.ctrl.rxBacklog.drop 1}
      exact rx_cq_writes t q c base depth
    · exact .refl _
  · exact .refl _

structure TxGeometry (d : Ena.Device) : Prop where
  queue : ∀ q, d.tx = some q → q.cqBase = enaTxCqBase ∧ q.depth = 256
  saved : d.tx = none → d.ctrl.txPending ≠ [] →
    d.ctrl.txCqBase = enaTxCqBase ∧ d.ctrl.txDepth = 256

theorem TxGeometry.target (h : TxGeometry d) : TxTarget d := by
  cases eq : d.tx with
  | none =>
    intro pending
    obtain ⟨base,depth⟩ := h.saved eq pending
    exact TxTarget.latched eq base depth pending
  | some q =>
    obtain ⟨base,depth⟩ := h.queue q eq
    exact .live eq base depth

private theorem one_tx (h : TxGeometry s.nic) (run : txOne s = some t) :
    TxGeometry t.nic ∧ t.journal = s.journal := by
  unfold txOne at run
  obtain ⟨q,eq,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨id,f⟩,_,run⟩ := Option.bind_eq_some_iff.mp run
  cases run
  refine ⟨⟨?_,fun no => by cases no⟩,rfl⟩
  intro next got
  obtain rfl := Option.some.inj got
  exact h.queue q eq

private theorem consume_tx (h : TxGeometry s.nic) (n : Nat) :
    let t := consume txOne s n
    TxGeometry t.nic ∧ t.journal = s.journal := by
  induction n generalizing s with
  | zero => exact ⟨h,rfl⟩
  | succ n ih =>
    rw [consume]
    cases eq : txOne s with
    | none => exact ⟨h,rfl⟩
    | some t =>
      obtain ⟨g,log⟩ := one_tx h eq
      exact ⟨(ih g).1,(ih g).2.trans log⟩

theorem fetch_tx (h : TxGeometry s.nic) (tail : Nat) :
    let t := ioNotify s true tail
    TxGeometry t.nic ∧ t.journal = s.journal := by
  simp only [ioNotify,Id.run,pure,ite_true]
  split
  · split
    · exact ⟨h,rfl⟩
    split
    · exact consume_tx h _
    · exact ⟨h,rfl⟩
  · exact ⟨h,rfl⟩

def fetch (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) : Kernel.Proofs.Checked.Ena.Step cfg m :=
  match s.nic.ctrl.txTail with
  | none => s
  | some tail =>
    if i.txFetchReady then ioNotify (withCtrl s {s.nic.ctrl with txTail := none}) true tail
    else s

theorem TxGeometry.fetch (h : TxGeometry s.nic) (i : Ena.Input) :
    TxGeometry (DmaRun.fetch s i).nic := by
  dsimp only [DmaRun.fetch]
  split
  · exact h
  split
  · rename_i tail _ _
    let t := withCtrl s {s.nic.ctrl with txTail := none}
    have ok : TxGeometry t.nic := ⟨h.queue,h.saved⟩
    exact (fetch_tx ok tail).1
  · exact h

theorem Completion.writes (h : Completion s t) :
    WritesIn s t (fun a => 0x1603000 ≤ a ∧ a < 0x1603800) := by
  rcases h with rfl | ⟨_,_,_,_,_,burst⟩
  · exact .refl _
  apply burst.writesIn
  intro a ha
  obtain ⟨j,hj,addr⟩ := List.mem_map.mp ha
  have small : j < 8 := by simp at hj; omega
  change 0x1603000 + 8 * (s.nic.ctrl.txCompleted % 256) + j = a at addr
  omega

theorem transmit_writes (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (layout : TxGeometry s.nic) :
    WritesIn s (serviceTx s i) (fun a => 0x1603000 ≤ a ∧ a < 0x1603800) := by
  have done (x : Kernel.Proofs.Checked.Ena.Step cfg m) (h : TxGeometry x.nic) (same : x.journal = s.journal) :
      WritesIn s (completeTx x i.txReady) (fun a => 0x1603000 ≤ a ∧ a < 0x1603800) := by
    refine WritesIn.trans ?_ (completion x _ dma h.target).writes
    exact ⟨[],by rw [same,List.append_nil],by simp⟩
  dsimp only [serviceTx]
  split
  · exact done _ layout rfl
  split
  · rename_i tail _ _
    let t := withCtrl s {s.nic.ctrl with txTail := none}
    have ok : TxGeometry t.nic := ⟨layout.queue,layout.saved⟩
    exact done _ (fetch_tx ok tail).1 (fetch_tx ok tail).2
  · exact done _ layout rfl

end Kernel.Proofs.Direct.DmaRun
