import Kernel.Proofs.DmaRunResult
import Kernel.Proofs.DmaRunServiceTargets
import Kernel.Proofs.EgressRunDebt

namespace Kernel.Proofs.Direct.EgressRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
open scoped Service
open Service.Shadow (Upon)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
openEnaInternals

variable {cfg : Ena.Config} {m : Ram} {s t : Kernel.Proofs.Checked.Ena.Step cfg m} {i : Ena.Input}
  {d z : Ena.Device} {tail id : Nat} {fs : List ByteArray}

def SqActive (d : Ena.Device) : Prop :=
  d.ctrl.txSqDestroyed = false ∧
    ((d.adminHead = 11 ∧ d.ctrl.adminTail = some 12) ∨
      (d.adminHead = 12 ∧ d.ctrl.failed = true))

structure DebtUpdate (cfg : Ena.Config) (d : Ena.Device) (m : Ram)
    (z : Ena.Device) (fs : List ByteArray) : Prop where
  tail : ∀ t, z.ctrl.txTail = some t →
    d.ctrl.txTail = some t ∧ z.tx = d.tx ∧
    (d.ctrl.txPending = [] → z.ctrl.txPending = [] ∧
      z.ctrl.txCompleted = d.ctrl.txCompleted ∧ fs = [] ∧ (SqActive d → SqActive z))
  pending : z.ctrl.txPending = [] ∨ ∃ id,
    z.ctrl.txPending = [id] ∧ z.ctrl.txCompleted = d.ctrl.txCompleted ∧
    ((d.checkedOwedTx cfg m = .fetched ⟨d.ctrl.txCompleted,id⟩ ∧ fs = []) ∨
      ∃ f, d.checkedOwedTx cfg m = .unfetched ⟨d.ctrl.txCompleted,id⟩ f ∧ fs = [f])

private theorem notify_clears (s : Kernel.Proofs.Checked.Ena.Step cfg m) (v : Nat)
    (none : s.nic.ctrl.txTail = Option.none) : (ioNotify s true v).nic.ctrl.txTail = Option.none := by
  let P := fun t : Kernel.Proofs.Checked.Ena.Step cfg m => t.nic.ctrl.txTail = Option.none
  have one (t : Kernel.Proofs.Checked.Ena.Step cfg m) (h : P t) : Upon P (txOne t) := by
    simp only [txOne]
    apply Upon.input
    intro q _
    apply Upon.input
    rintro ⟨j,f⟩ _
    exact .some h
  simp only [ioNotify,Id.run,pure,↓reduceIte]
  split
  · split
    · exact none
    · split
      · exact Upon.loop (P := P) one none _
      · exact none
  · exact none

private theorem fetch_same (live : (DmaRun.fetch s i).nic.ctrl.txTail = some tail) :
    DmaRun.fetch s i = s := by
  cases h : s.nic.ctrl.txTail with
  | none => simp only [DmaRun.fetch,h]
  | some v =>
    cases go : i.txFetchReady with
    | false => simp only [DmaRun.fetch,h,go,Bool.false_eq_true,ite_false]
    | true =>
      simp only [DmaRun.fetch,h,go,ite_true] at live
      rw [notify_clears _ _ rfl] at live
      contradiction

private theorem fetch_old (valid : d.checkedOwedTx cfg m ≠ .invalid)
    (held : DmaRun.TxHeld d s.nic) (old : d.ctrl.txPending = [id]) :
    (DmaRun.fetch s i).txFrames = s.txFrames := by
  cases live : s.nic.ctrl.txTail with
  | none => simp only [DmaRun.fetch,live]
  | some t =>
    obtain ⟨prior,eq⟩ := held.tail t live
    rcases DmaRun.debt_at_tail valid prior with ⟨_,q,tx,zero⟩ | ⟨_,_,_,unpaid⟩
    · simp only [DmaRun.fetch,live]
      split
      · simp only [ioNotify,Id.run,pure,queue,withCtrl,eq.trans tx,zero,ite_true]
        split <;> rfl
      · rfl
    · rw [unpaid.empty] at old
      contradiction

private def Completed (s t : Kernel.Proofs.Checked.Ena.Step cfg m) : Prop :=
  t = s ∨ ∃ j rest, s.nic.ctrl.txPending = j :: rest ∧ t.nic = DmaRun.completeId s.nic rest

private theorem pending_source (valid : d.checkedOwedTx cfg m ≠ .invalid)
    (pre : DmaRun.Prepared d i s) (src : DmaRun.ReadyTx d s (DmaRun.fetch s i))
    (done : Completed (DmaRun.fetch s i) t) :
    t.nic.ctrl.txPending = [] ∨ ∃ j,
      t.nic.ctrl.txPending = [j] ∧ t.nic.ctrl.txCompleted = d.ctrl.txCompleted ∧
      ((d.checkedOwedTx cfg m = .fetched ⟨d.ctrl.txCompleted,j⟩ ∧ t.txFrames.reverse = []) ∨
        ∃ f, d.checkedOwedTx cfg m = .unfetched ⟨d.ctrl.txCompleted,j⟩ f ∧ t.txFrames.reverse = [f]) := by
  rcases done with rfl | ⟨j,rest,live,next⟩
  · cases h : (DmaRun.fetch s i).nic.ctrl.txPending with
    | nil => exact .inl rfl
    | cons j rest =>
      obtain ⟨rfl,old | ⟨f,owe,tx⟩⟩ := src.source j rest h
      · refine .inr ⟨j,rfl,src.count,.inl ⟨old.2,?_⟩⟩
        rw [fetch_old valid pre.held old.1,pre.tx]
        rfl
      · refine .inr ⟨j,rfl,src.count,.inr ⟨f,owe,?_⟩⟩
        rw [tx,pre.tx]
        rfl
  · have nil := (src.source j rest live).1
    rw [next,nil]
    exact .inl rfl

theorem DebtUpdate.transmit (reads : ReadsTx cfg d m)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (pre : DmaRun.Prepared d i s)
    (clean : DmaRun.JournalAway DmaRun.InputByte s.journal)
    (keep : SqActive d → s.nic.ctrl.txTail = none ∨ SqActive s.nic) :
    DebtUpdate cfg d m (serviceTx s i).nic (serviceTx s i).txFrames.reverse := by
  have _ := dma
  have src := (DmaRun.paired_fetch (s := s) (t := s) ⟨rfl,rfl,rfl⟩ i reads
    pre.held (DmaRun.keeps_self reads.sources) clean).2
  have done : Completed (DmaRun.fetch s i) (serviceTx s i) :=
    DmaRun.completion_state (DmaRun.fetch s i) i.txReady
  refine ⟨?_,pending_source reads.valid pre src done⟩
  intro tail live
  have fetched : (DmaRun.fetch s i).nic.ctrl.txTail = some tail := by
    rcases done with eq | ⟨_,_,_,eq⟩
    · rw [eq] at live
      exact live
    · rw [eq] at live
      exact live
  have unserved := fetch_same fetched
  rw [unserved] at fetched done
  obtain ⟨orig,tx⟩ := pre.held.tail _ fetched
  refine ⟨orig,?_,?_⟩
  · rcases done with eq | ⟨_,_,_,eq⟩ <;> rw [eq] <;> exact tx
  · intro none
    have empty := pre.held.pending.trans none
    rcases done with eq | ⟨_,_,hit,_⟩
    · rw [eq,pre.tx]
      refine ⟨empty,pre.held.count,rfl,fun h => (keep h).resolve_left ?_⟩
      intro cancel
      rw [cancel] at fetched
      contradiction
    · rw [empty] at hit
      contradiction

theorem DebtUpdate.async {u : Ena.Device} (h : DebtUpdate cfg d m u fs) (rx : DmaRun.RxFrame u z) :
    DebtUpdate cfg d m z fs := by
  have left : DebtUpdate cfg d m (DmaRun.core u) fs := ⟨h.tail,h.pending⟩
  rw [← rx.same] at left
  exact ⟨left.tail,left.pending⟩

theorem DebtUpdate.service (e : PlatformEnv) (x : PlatformState)
    (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma)
    (armed : Service.Shadow.Rearmed x.nic.cfg x.nic.dev x.cpu.external)
    (read : x.nic.dev.ctrl.readRequest = none) (groups : x.nic.dev.ctrl.groups = 0)
    (wait : DmaRun.Waiting x.nic.cfg x.nic.dev x.cpu.external)
    (hw : DmaRun.UserReady x.nic.cfg x.nic.dev x.cpu.external)
    (reads : ReadsTx x.nic.cfg x.nic.dev x.cpu.external)
    (keep : let s := prepareService x.nic.cfg x.nic.dev x.cpu.external (e.nicInput x.stepNum) []
            SqActive x.nic.dev → s.nic.ctrl.txTail = none ∨ SqActive s.nic) :
    let z := RunSecurity.service e x x.cpu.external
    DebtUpdate x.nic.cfg x.nic.dev x.cpu.external z.nic.dev z.tx := by
  let i := e.nicInput x.stepNum
  let io := applyBar0Writes x.nic.cfg x.nic.dev x.cpu.external i
  have targets := DmaRun.user_targets i dma armed.events read (.inl groups) wait hw
  have clean := (DmaRun.prepare_inputs dma targets.prepare).1
  rw [armed.events] at clean
  have front : DebtUpdate x.nic.cfg x.nic.dev x.cpu.external io.nic io.txFrames := by
    unfold io applyBar0Writes
    rw [armed.events]
    exact .transmit reads dma (DmaRun.prepared i dma armed read (.inl groups) wait hw) clean keep
  exact front.async (DmaRun.async_frame x.nic.cfg io.nic io.ram (e.rxFrames x.stepNum) i)

end Kernel.Proofs.Direct.EgressRun
