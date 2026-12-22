import Kernel.Proofs.IngressIoPair

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
open Service (Both)
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

openEnaInternals

variable {cfg : Ena.Config} {m n : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m} {t : Kernel.Proofs.Checked.Ena.Step cfg n}

namespace IoPair

theorem hash (h : IoPair s t) (q : IoQueue) (pos id x y : Nat)
    (base : q.cqBase = cfg.dmaBase + 0x5000) (depth : q.depth = 256) :
    let a := ringEntry q.cqBase q.depth 16 q.head + 8
    let c := DmaCause.rxCq pos id q.head
    IoPair (putField s a 4 x c) (putField t a 4 y c) := by
  dsimp only [putField,ringEntry]
  rw [base,depth]
  apply List.foldl_rel (r := IoPair) h
  intro j hj u v pair
  apply pair.bytePair
  right
  have bound := List.mem_range.mp hj
  unfold IngressHashByte
  rw [h.mem.base,addr_nat (by omega)]
  change 0x1605000 ≤ _ ∧ _ < 0x1606000 ∧ 8 ≤ (_ - 0x1605000) % 16 ∧
    (_ - 0x1605000) % 16 < 12
  omega

theorem completion (h : IoPair s t) (q : IoQueue) (x y : RxCompletion)
    (base : q.cqBase = cfg.dmaBase + 0x5000) (depth : q.depth = 256)
    (eq : x.nonHash = y.nonHash) :
    IoPair (writeRxCq s q x) (writeRxCq t q y) := by
  have len := congrArg RxCompletion.len eq
  have id := congrArg RxCompletion.id eq
  have pos := congrArg RxCompletion.position eq
  have offset := congrArg (fun c : RxCompletion => c.metadata.offset) eq
  have reserved := congrArg (fun c : RxCompletion => c.metadata.reserved) eq
  have status := congrArg (fun c : RxCompletion => c.metadata.status) eq
  dsimp only [RxCompletion.nonHash,RxMetadata.nonHash] at len id pos offset reserved status
  dsimp only [writeRxCq]
  rw [len,id,pos,offset,reserved,status]
  apply setQueue
  iterate 4 apply scalar
  exact ((h.scalar _ _ _ _).scalar _ _ _ _).hash q _ _ _ _ base depth

private def dequeue (u : ControllerState) : ControllerState :=
  {u with pendingRx := u.rxBacklog.head?, rxBacklog := u.rxBacklog.drop 1}

private theorem dequeue_view (u : ControllerState) :
    ctrlView (dequeue u) = dequeue (ctrlView u) := by
  dsimp only [dequeue,ctrlView]
  cases u.rxBacklog <;> rfl

private theorem pop (h : IoPair s t) :
    IoPair (withCtrl s (dequeue s.nic.ctrl)) (withCtrl t (dequeue t.nic.ctrl)) :=
  h.ctrl dequeue dequeue_view

private def publish (cfg : Ena.Config) (i : Ena.Input) (d : Ena.Device)
    (c : RxCompletion) (q : IoQueue) : Bool :=
  i.rxReady && q.cqLive && liveRx cfg d q && c.producer == q.head &&
    c.position < q.posted && c.len > 0 &&
    !d.ctrl.rxPool.any (fun p => p.1 == c.position || field ⟨p.2⟩ 4 2 == c.id)

private theorem finish_case (i : Ena.Input) {x : RxCompletion} {q : IoQueue}
    (c : s.nic.ctrl.pendingRx = some x) (r : s.nic.rx = some q) :
    finishRx s i = if publish cfg i s.nic x q then
      writeRxCq (withCtrl s (dequeue s.nic.ctrl)) q x else s := by
  unfold finishRx
  rw [c,r]
  rfl

private theorem paired_guard (h : IoPair s t) (i : Ena.Input) {x y : RxCompletion}
    (same : x.nonHash = y.nonHash) (q : IoQueue) :
    publish cfg i s.nic x q = publish cfg i t.nic y q := by
  have len := congrArg RxCompletion.len same
  have id := congrArg RxCompletion.id same
  have pos := congrArg RxCompletion.position same
  have prod := congrArg RxCompletion.producer same
  dsimp only [RxCompletion.nonHash,RxMetadata.nonHash] at len id pos prod
  simp only [publish,liveRx,h.resetting,h.rxPool,len,id,pos,prod]

theorem finish (h : IoPair s t) (i : Ena.Input) (layout : DmaRun.RxCqTarget s.nic) :
    IoPair (finishRx s i) (finishRx t i) := by
  have eq := h.pending
  cases hx : s.nic.ctrl.pendingRx <;> cases hy : t.nic.ctrl.pendingRx <;> rw [hx,hy] at eq
  · simp only [finishRx,hx,hy]
    exact h
  · contradiction
  · contradiction
  · rename_i x y
    have same : x.nonHash = y.nonHash := Option.some.inj eq
    cases hq : t.nic.rx with
    | none =>
      simp only [finishRx,hx,hy,h.rxQueue,hq]
      exact h
    | some q =>
      rw [finish_case i hx (h.rxQueue.trans hq),finish_case i hy hq,h.paired_guard i same]
      split
      · obtain ⟨base,depth⟩ := layout x q hx (h.rxQueue.trans hq)
        exact h.pop.completion q x y (by rw [base,h.mem.base]; rfl) depth same
      · exact h

end IoPair

end Kernel.Proofs.Direct.RunIngress
