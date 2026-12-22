import Kernel.Proofs.EgressRunFetch
import Kernel.Proofs.DmaRunServiceTargets

namespace Kernel.Proofs.Direct.EgressRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
openEnaInternals

variable {cfg : Ena.Config} {m : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m} {d : Ena.Device}
  {p : Nat} {f : ByteArray} {i : Ena.Input}

def Acknowledging (d z : Ena.Device) : Prop :=
  z = d ∨ z = DmaRun.completeId d []

def advanceHead (d : Ena.Device) (q : IoQueue) : Ena.Device :=
  { d with tx := some { q with head := q.head + 1 }
           ctrl := {d.ctrl with txTail := none, txPending := [0]} }

theorem idle_service (i : Ena.Input) (tail : s.nic.ctrl.txTail = none)
    (empty : s.nic.ctrl.txPending = []) : serviceTx s i = s := by
  simp only [serviceTx,tail,completeTx,empty]

private theorem ack (_dma : cfg.dma = c6iMetalLayout.nicDma) (ready : Bool)
    (single : s.nic.ctrl.txPending = [0]) :
    Acknowledging s.nic (completeTx s ready).nic := by
  rcases DmaRun.completion_state s ready with eq | ⟨id,rest,h,dev⟩
  · exact .inl (congrArg Kernel.Proofs.Checked.Ena.Step.nic eq)
  · rw [single] at h
    obtain ⟨rfl,rfl⟩ := List.cons.inj h
    exact .inr dev

theorem pending_service (i : Ena.Input) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (tail : s.nic.ctrl.txTail = none) (single : s.nic.ctrl.txPending = [0]) :
    (serviceTx s i).txFrames = s.txFrames ∧ Acknowledging s.nic (serviceTx s i).nic := by
  simp only [serviceTx,tail]
  exact ⟨completeTx_frames ..,ack dma i.txReady single⟩

theorem ReadyToFetch.defer (h : ReadyToFetch s.nic p) (wait : i.txFetchReady = false) :
    serviceTx s i = s := by
  simp only [serviceTx,h.tail,wait,Bool.false_eq_true,↓reduceIte,completeTx,h.pending]

private def enqueue (s : Kernel.Proofs.Checked.Ena.Step cfg m) (q : IoQueue) (f : ByteArray) : Kernel.Proofs.Checked.Ena.Step cfg m :=
  {s with nic := advanceHead s.nic q, txFrames := f :: s.txFrames}

private theorem takeOne {q : IoQueue} (r : ReadyToFetch s.nic p)
    (qeq : s.nic.tx = some q) (sq : q.sqBase = some enaTxSqBase)
    (cq : q.cqBase = enaTxCqBase) (depth : q.depth = 256) (head : q.head = p)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (wire : WireAt s.ram p f)
    (go : i.txFetchReady = true) : DmaRun.fetch s i = enqueue s q f := by
  let t := withCtrl s {s.nic.ctrl with txTail := none}
  have qt : t.nic.tx = some q := qeq
  have pending : t.nic.ctrl.txPending = [] := r.pending
  have read : readTx cfg t.nic t.ram q = some (0,f) :=
    wire.decode dma pending sq cq depth head
  have one : txOne t = some (enqueue s q f) := by
    unfold txOne
    rw [qt]
    simp only [bind,Option.bind_some]
    rw [read]
    simp only [Option.bind_some,pending,List.nil_append]
    rfl
  have adv : advance q.head ((p+1) % 65536) q.depth = some 1 := by
    rw [head,depth]
    exact advance_one p
  have valid : q.sqBase.isNone = false := by rw [sq]; rfl
  rw [DmaRun.fetch,r.tail]
  dsimp only
  rw [ite_eq_left go]
  change ioNotify t true ((p+1) % 65536) = _
  simp only [ioNotify,Id.run,pure,queue,↓reduceIte,qt,valid,Bool.false_eq_true,adv]
  rw [consume,one]
  rfl

theorem ReadyToFetch.send (h : ReadyToFetch s.nic p) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (wire : WireAt s.ram p f) (go : i.txFetchReady = true) :
    (serviceTx s i).txFrames = f :: s.txFrames ∧
    ∃ q, s.nic.tx = some q ∧ q.head = p ∧
      Acknowledging (advanceHead s.nic q) (serviceTx s i).nic := by
  obtain ⟨q,tx,sq,cq,depth,head,_⟩ := h.queue
  have select := takeOne h tx sq cq depth head dma wire go
  rw [show serviceTx s i = completeTx (DmaRun.fetch s i) i.txReady from rfl,
    select,completeTx_frames]
  exact ⟨rfl,q,tx,head,ack (s := enqueue s q f) dma i.txReady rfl⟩

end Kernel.Proofs.Direct.EgressRun
