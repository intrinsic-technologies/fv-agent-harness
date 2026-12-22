import Kernel.Proofs.DmaRunDataWrites
import Kernel.Proofs.DmaRunDebt

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
openEnaInternals

variable {cfg : Ena.Config} {m n : Ram} {s a : Kernel.Proofs.Checked.Ena.Step cfg m} {t : Kernel.Proofs.Checked.Ena.Step cfg n}
  {d : Ena.Device} {q : IoQueue} {id tail : Nat} {f : ByteArray}

structure Same (s : Kernel.Proofs.Checked.Ena.Step cfg m) (t : Kernel.Proofs.Checked.Ena.Step cfg n) : Prop where
  nic : s.nic = t.nic
  tx : s.txFrames = t.txFrames
  log : s.journalRev = t.journalRev

theorem Same.journal (h : Same s t) : s.journal = t.journal := congrArg List.reverse h.log

theorem Same.bar (h : Same s t) (eq : Frame cfg.bar0Range.contains m n) :
    Frame cfg.bar0Range.contains s.ram t.ram := by
  have x : s.ram = replayWrites m s.journal := s.replayed.symm
  have y : t.ram = replayWrites n t.journal := t.replayed.symm
  rw [x,y,h.journal]
  exact Service.replay_agree _ eq

theorem Same.ctrl (h : Same s t) (v : ControllerState) : Same (withCtrl s v) (withCtrl t v) := by
  simp only [withCtrl,h.nic]
  exact ⟨rfl,h.tx,h.log⟩

theorem Same.byte (h : Same s t) (a : Nat) (v : UInt8) (c : DmaCause) :
    Same (putByte s a v c) (putByte t a v c) := by
  dsimp only [putByte]
  split
  · exact ⟨h.nic,h.tx,congrArg (List.cons _) h.log⟩
  · exact h

theorem Same.field (h : Same s t) (a len v : Nat) (c : DmaCause) :
    Same (putField s a len v c) (putField t a len v c) :=
  List.foldl_rel (r := Same) h (fun _ _ _ _ h' => h'.byte _ _ _)

theorem Same.bytes (h : Same s t) (a : Nat) (v : ByteArray) (c : DmaCause) :
    Same (putBytes s a v c) (putBytes t a v c) :=
  List.foldl_rel (r := Same) h (fun _ _ _ _ h' => h'.byte _ _ _)

theorem Same.complete (h : Same s t) (r : Bool) :
    Same (completeTx s r) (completeTx t r) := by
  simp only [completeTx,h.nic]
  split
  · exact h
  · split
    · apply Same.ctrl
      apply Same.byte
      repeat' apply Same.field
      exact h
    · exact h

def nonTx (d : Ena.Device) : Ena.Device :=
  {d with tx := none, ctrl := {d.ctrl with txPending := [], txCompleted := 0, txTail := none}}

structure ReadyTx (d : Ena.Device) (s a : Kernel.Proofs.Checked.Ena.Step cfg m) : Prop where
  log : a.journal = s.journal
  keep : nonTx a.nic = nonTx s.nic
  count : a.nic.ctrl.txCompleted = d.ctrl.txCompleted
  source : ∀ id rest, a.nic.ctrl.txPending = id :: rest →
    rest = [] ∧
    ((d.ctrl.txPending = [id] ∧ d.checkedOwedTx cfg m = .fetched ⟨d.ctrl.txCompleted,id⟩) ∨
      ∃ f, d.checkedOwedTx cfg m = .unfetched ⟨d.ctrl.txCompleted,id⟩ f ∧ a.txFrames = f :: s.txFrames)

private theorem no_new (valid : d.checkedOwedTx cfg m ≠ .invalid) (held : TxHeld d s.nic)
    (log : a.journal = s.journal) (keep : nonTx a.nic = nonTx s.nic)
    (pending : a.nic.ctrl.txPending = s.nic.ctrl.txPending)
    (count : a.nic.ctrl.txCompleted = s.nic.ctrl.txCompleted) : ReadyTx d s a := by
  refine ⟨log,keep,count.trans held.count,?_⟩
  intro id rest hp
  rw [pending,held.pending] at hp
  rcases pending_or_fetched valid with empty | ⟨j,hj,owe⟩
  · rw [empty] at hp
    contradiction
  · obtain ⟨rfl,rfl⟩ := List.cons.inj (hp.symm.trans hj)
    exact ⟨rfl,.inl ⟨hj,owe⟩⟩

private def clearTail (s : Kernel.Proofs.Checked.Ena.Step cfg m) := withCtrl s {s.nic.ctrl with txTail := none}

private theorem fetch_zero (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input)
    (live : s.nic.ctrl.txTail = some tail) (go : i.txFetchReady = true)
    (qeq : s.nic.tx = some q) (zero : advance q.head tail q.depth = some 0) :
    fetch s i = clearTail s := by
  simp only [fetch,live,go,↓reduceIte,ioNotify,Id.run,pure,queue,clearTail,withCtrl,qeq,zero]
  split <;> rfl

private def addTx (s : Kernel.Proofs.Checked.Ena.Step cfg m) (q : IoQueue) (id : Nat) (f : ByteArray) :=
  let u := withCtrl s {s.nic.ctrl with txTail := none, txPending := [id]}
  withQueue {u with txFrames := f :: s.txFrames} true {q with head := q.head + 1}

private theorem selected {α β : Type} {v : Option α} {g : α → Option β} {x : α} {y : β}
    (sel : v = some x) (out : g x = some y) : (v >>= g) = some y := by
  rw [sel]
  exact out

private theorem fetch_one (s : Kernel.Proofs.Checked.Ena.Step cfg n) (i : Ena.Input)
    (posted : EgressRun.PostedTx d m q.head id) (held : TxHeld d s.nic)
    (live : s.nic.ctrl.txTail = some tail) (go : i.txFetchReady = true)
    (u : Unfetched cfg d m tail q id f) (keep : KeepsTx cfg d m n)
    (clean : JournalAway InputByte s.journal) :
    fetch s i = addTx s q id f := by
  have oldQueue := (held.tail tail live).2.trans u.queue
  obtain ⟨hi,sz,eq⟩ := keep _ _ _ u.owed
  have hit := read_tx_stage (clearTail s) u.read u.queue posted hi sz eq (clean.step (s := s))
  have one : txOne (clearTail s) = some (addTx s q id f) := by
    have qeq : (clearTail s).nic.tx = some q := oldQueue
    have empty : (clearTail s).nic.ctrl.txPending = [] := held.pending.trans u.empty
    unfold txOne
    apply selected qeq
    apply selected hit
    simp only [empty,List.nil_append]
    rfl
  rw [fetch,live]
  dsimp only
  rw [ite_eq_left go]
  change ioNotify (clearTail s) true tail = _
  have qeq : (clearTail s).nic.tx = some q := oldQueue
  simp only [ioNotify,Id.run,pure,queue,↓reduceIte,qeq,u.sq,Bool.false_eq_true,u.count]
  rw [consume,one]
  rfl

theorem paired_fetch (h : Same s t) (i : Ena.Input)
    (reads : EgressRun.ReadsTx cfg d m) (held : TxHeld d s.nic)
    (keep : KeepsTx cfg d m n) (clean : JournalAway InputByte s.journal) :
    Same (fetch s i) (fetch t i) ∧ ReadyTx d s (fetch s i) := by
  have valid := reads.valid
  have rest : ReadyTx d s s := no_new valid held rfl rfl rfl rfl
  have other : TxHeld d t.nic := h.nic ▸ held
  cases live : s.nic.ctrl.txTail with
  | none =>
    simp only [fetch,← h.nic,live]
    exact ⟨h,rest⟩
  | some tail =>
    have right : t.nic.ctrl.txTail = some tail := h.nic ▸ live
    cases go : i.txFetchReady with
    | false =>
      simp only [fetch,live,right,go,Bool.false_eq_true,↓reduceIte]
      exact ⟨h,rest⟩
    | true =>
      rcases debt_at_tail valid (held.tail _ live).1 with ⟨_,q,hq,zero⟩ | ⟨q,id,f,u⟩
      · rw [fetch_zero s i live go ((held.tail _ live).2.trans hq) zero,
          fetch_zero t i right go ((other.tail _ right).2.trans hq) zero]
        refine ⟨?_,no_new valid held rfl rfl rfl rfl⟩
        unfold clearTail
        rw [h.nic]
        exact h.ctrl _
      · have posted := (reads.sources _ _ _ u.owed).1
        have orig := keeps_self reads.sources
        have rightClean : JournalAway InputByte t.journal := by rw [← h.journal]; exact clean
        rw [fetch_one s i posted held live go u orig clean,
          fetch_one t i posted other right go u keep rightClean]
        refine ⟨?_,rfl,rfl,held.count,?_⟩
        · simp only [addTx,withQueue,withCtrl,h.nic,h.tx]
          exact ⟨rfl,rfl,h.log⟩
        · intro j rest hp
          change [id] = j :: rest at hp
          obtain ⟨rfl,rfl⟩ := List.cons.inj hp
          exact ⟨rfl,.inr ⟨f,by rw [← u.producer]; exact u.owed,rfl⟩⟩

theorem paired_tx (h : Same s t) (i : Ena.Input) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (reads : EgressRun.ReadsTx cfg d m) (held : TxHeld d s.nic)
    (keep : KeepsTx cfg d m n) (clean : JournalAway InputByte s.journal)
    (geometry : TxGeometry s.nic) :
    Same (serviceTx s i) (serviceTx t i) ∧ ReadyTx d s (fetch s i) ∧
      Completion (fetch s i) (serviceTx s i) :=
  let r := paired_fetch h i reads held keep clean
  ⟨r.1.complete i.txReady,r.2,completion _ i.txReady dma (geometry.fetch i).target⟩

end Kernel.Proofs.Direct.DmaRun
