import Kernel.Proofs.EgressRunWire
import Kernel.Proofs.EgressRunBar
import Kernel.Proofs.RunIngressConfig

namespace Kernel.Proofs.Direct.EgressRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Proofs.Checked.Ena
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {cfg : Ena.Config} {m : Ram} {d : Ena.Device} {p : Nat} {f : ByteArray}

structure ReadyToFetch (d : Ena.Device) (p : Nat) : Prop where
  queue : ∃ q, d.tx = some q ∧ q.sqBase = some enaTxSqBase ∧ q.cqBase = enaTxCqBase ∧
    q.depth = 256 ∧ q.head = p ∧ q.cqLive = true
  enabled : d.ctrl.txSqDestroyed = false
  tail : d.ctrl.txTail = some ((p + 1) % 65536)
  pending : d.ctrl.txPending = []
  completed : d.ctrl.txCompleted = p

theorem ReadyToFetch.inspect (r : ReadyToFetch d p)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (h : WireAt m p f) :
    d.checkedOwedTx cfg m = .unfetched ⟨p,0⟩ f := by
  obtain ⟨q,tx,sq,cq,depth,head,_⟩ := r.queue
  have decoded := h.decode dma r.pending sq cq depth head
  simp [Device.checkedOwedTx, r.tail, tx, head, depth, advance_one, r.pending, r.completed,
    r.enabled, decoded]

theorem ReadyToFetch.posted (r : ReadyToFetch d p) (h : WireAt m p f) :
    PostedTx d m p 0 := by
  obtain ⟨q,tx,sq,_,depth,head,_⟩ := r.queue
  exact ⟨⟨q,tx,head,sq,depth⟩,_,h.reads.1,(wire_buffer p f.size).trans (by decide)⟩

theorem ReadyToFetch.readsTx (r : ReadyToFetch d p) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (h : WireAt m p f) : ReadsTx cfg d m := by
  have debt := r.inspect dma h
  constructor
  · simp [debt]
  · intro p' id' f' eq
    rw [debt] at eq
    cases eq
    exact ⟨r.posted h,by decide,Nat.le_trans h.hi (by decide)⟩

theorem ReadyToFetch.waiting {c : PlatformState} (r : ReadyToFetch c.nic.dev p)
    (dma : c.nic.cfg.dma = c6iMetalLayout.nicDma) (h : WireAt c.cpu.external p f) :
    Waiting c p 0 f := by
  obtain ⟨q,tx,sq,cq,depth,head,_⟩ := r.queue
  exact waiting_of_wire dma tx sq cq depth head r.enabled r.tail r.pending r.completed
    h.lo h.hi h.reads.1 h.reads.2

theorem WireAt.during (h : WireAt m p f) (step : Kernel.Proofs.Checked.Ena.Step cfg m)
    (keep : Frame DmaRun.InputByte m step.ram) : WireAt step.ram p f :=
  h.frame (keep.mono fun _ ha => ha.dma h.hi)

abbrev prepared (cfg : Ena.Config) (d : Ena.Device) (m : Ram) (i : Ena.Input) :=
  prepareService cfg d m i (barEvents cfg m)

theorem no_tail (i : Ena.Input)
    (tail : (prepared cfg d m i).nic.ctrl.txTail = none) :
    (applyBar0Writes cfg d m i).txFrames = [] := by
  let t := prepared cfg d m i
  have none : t.nic.ctrl.txTail = none := tail
  change (serviceTx t i).txFrames.reverse = []
  unfold serviceTx
  rw [completeTx_frames,none]
  exact congrArg List.reverse (prepare_frames ..)

end Kernel.Proofs.Direct.EgressRun
