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

theorem tx_request (h : IoPair s t) {q : IoQueue} {id : Nat} {frame : ByteArray}
    (hq : s.nic.tx = some q) (wire : EgressRun.PostedTx s.nic s.ram q.head id)
    (small : id < 32) (size : frame.size ≤ 2048)
    (read : readTx cfg s.nic s.ram q = some (id,frame)) :
    Both IoPair (txOne s) (txOne t) := by
  have right := h.txQueue.symm.trans hq
  have other := (h.mem.tx_read (f := t.nic) hq wire small size read).symm.trans read
  simp only [txOne,hq,right,bind,Option.bind_some,read,other]
  have fetch := h.ctrl (fun z => {z with txPending := z.txPending ++ [id]}) (fun _ => rfl)
  exact .some ((fetch.fetched frame).setQueue _ _)

theorem tx_cq (h : IoPair s t) (ready : Bool) :
    IoPair (completeTx s ready) (completeTx t ready) := by
  simp only [completeTx,h.txFenced]
  rw [h.restore]
  dsimp only
  split
  · exact h
  · rename_i id ids _
    split
    · apply ctrlPair
      · apply byte
        iterate 3 apply scalar
        exact h
      · simp only [ctrlView,h.pending,h.backlog]
    · exact h

private theorem filter_ids (o : Option RxCompletion) :
    (o.map RxCompletion.nonHash).toList = o.toList.map RxCompletion.nonHash := by
  cases o <;> rfl

theorem pendingIds (h : IoPair s t) :
    (s.nic.ctrl.pendingRx.toList ++ s.nic.ctrl.rxBacklog).map (·.id) =
    (t.nic.ctrl.pendingRx.toList ++ t.nic.ctrl.rxBacklog).map (·.id) := by
  have eq : (s.nic.ctrl.pendingRx.map RxCompletion.nonHash).toList ++
      s.nic.ctrl.rxBacklog.map RxCompletion.nonHash =
      (t.nic.ctrl.pendingRx.map RxCompletion.nonHash).toList ++
      t.nic.ctrl.rxBacklog.map RxCompletion.nonHash := by rw [h.pending,h.backlog]
  rw [filter_ids,filter_ids,← List.map_append,← List.map_append] at eq
  have ids := congrArg (List.map RxCompletion.id) eq
  rw [List.map_map,List.map_map] at ids
  exact ids

theorem notify (h : IoPair s t) (tail : Nat) (layout : RxSqLayout s.nic) :
    IoPair (ioNotify s false tail) (ioNotify t false tail) := by
  simp only [ioNotify,← h.queueEq,Id.run,pure,h.rxPool,h.pendingIds,Bool.false_eq_true,ite_false]
  split
  · rename_i q hq
    split
    · exact h
    · split
      · split
        · exact h
        · split
          · rename_i base hb
            split
            · exact h
            · obtain ⟨sq,depth⟩ := layout q base hq hb
              have read (pos : Nat) : readBytes s.ram (ringEntry base q.depth 16 pos) 16 =
                  readBytes t.ram (ringEntry base q.depth 16 pos) 16 := by
                rw [sq,depth,show enaRxSqBase = cfg.dmaBase + 0x6000 by rw [h.mem.base]; rfl]
                exact h.mem.rx_sq _
              simp only [read]
              split
              · rename_i published _
                split
                · exact h
                · exact (h.setQueue _ _).ctrl
                    (fun z => {z with rxPool := t.nic.ctrl.rxPool ++ published}) (fun _ => rfl)
              · exact h
          · exact h
      · exact h
  · exact h

private theorem once (h : IoPair s t) (one : Both IoPair (txOne s) (txOne t)) :
    IoPair (consume txOne s 1) (consume txOne t 1) := by
  rw [consume,consume]
  generalize txOne s = a at one ⊢
  generalize txOne t = b at one ⊢
  cases one with
  | none => exact h
  | some pair => exact pair

private theorem notify_tx (h : IoPair s t) (tail : Nat) (ht : s.nic.ctrl.txTail = some tail)
    (ok : EgressRun.ReadsTx cfg s.nic s.ram) :
    IoPair (ioNotify (withCtrl s {s.nic.ctrl with txTail := none}) true tail)
      (ioNotify (withCtrl t {t.nic.ctrl with txTail := none}) true tail) := by
  let u := withCtrl s {s.nic.ctrl with txTail := none}
  let v := withCtrl t {t.nic.ctrl with txTail := none}
  have pair : IoPair u v := h.ctrl (fun z => {z with txTail := none}) (fun _ => rfl)
  have valid := ok.valid
  cases hq : s.nic.tx with
  | none => simp [Device.checkedOwedTx,ht,hq] at valid
  | some q =>
    have left : u.nic.tx = some q := hq
    have right := pair.txQueue.symm.trans left
    change IoPair (ioNotify u true tail) (ioNotify v true tail)
    simp only [ioNotify,queue,Id.run,pure,ite_true,left,right]
    split
    · exact pair
    cases hn : advance q.head tail q.depth with
    | none => exact pair
    | some k =>
      cases k with
      | zero => exact pair
      | succ k =>
        have ne : (k + 1 != 0) = true := by simp
        simp only [Device.checkedOwedTx,Id.run,pure,ht,hq,hn,ne,ite_true] at valid
        split at valid
        · exact (valid rfl).elim
        · rename_i good
          cases hr : readTx cfg s.nic s.ram q with
          | none => rw [hr] at valid; exact (valid rfl).elim
          | some result =>
            obtain ⟨id,frame⟩ := result
            have debt : s.nic.checkedOwedTx cfg s.ram = .unfetched ⟨q.head,id⟩ frame := by
              simp only [Device.checkedOwedTx,Id.run,pure,ht,hq,hn,ne,ite_true,ite_eq_right good,hr]
            obtain ⟨wire,small,size⟩ := ok.sources _ _ _ debt
            have posted : EgressRun.PostedTx u.nic u.ram q.head id := ⟨wire.queue,wire.descriptor⟩
            simp only [Bool.or_eq_true,bne_iff_ne,not_or] at good
            have zero : k = 0 := by omega
            subst k
            exact pair.once (pair.tx_request left posted small size hr)

theorem transmit (h : IoPair s t) (i : Ena.Input)
    (read : i.txFetchReady → EgressRun.ReadsTx cfg s.nic s.ram) :
    IoPair (serviceTx s i) (serviceTx t i) := by
  simp only [serviceTx,← h.txTail]
  apply tx_cq
  split
  · exact h
  · rename_i tail ht
    split
    · rename_i ready
      exact h.notify_tx tail ht (read ready)
    · exact h

end IoPair

end Kernel.Proofs.Direct.RunIngress
