import Kernel.Proofs.NicExecCommandRequest
import Kernel.Proofs.NicExecCommandLayout
import Kernel.Proofs.FlowCertGroupsReply
import Kernel.Proofs.FlowCertQueueNotify
import Kernel.Proofs.DmaRunDataWrites
import Kernel.Proofs.RxPostSelect

namespace Kernel.Proofs.Direct.NicExec.Admin
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open NicAdmin FlowCert NicBar
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {cfg : Ena.Config} {m n : Ram} {s a t : Kernel.Proofs.Checked.Ena.Step cfg m} {d z : Ena.Device}
  {h : Nat}

def payload (h : Nat) (m : Ram) : Prop :=
  match h with
  | 2 => GroupsReply m
  | 5 => CqReply 5 0 m
  | 6 => SqReply 6 0x1040 m
  | 7 => CqReply 7 1 m
  | 8 => SqReply 8 0x1044 m
  | _ => True

theorem payload.frame (data : payload h m) (keep : Frame (Window enaAcqBase 2048) m n) :
    payload h n := by
  have part (j len : Nat) (le : len ≤ 56) : Frame (Window (slot j + 8) len) m n := by
    apply keep.mono
    intro p hp
    obtain ⟨lo,hi⟩ := slot_range j
    unfold Window
    unfold Window at hp
    omega
  match h with
  | 0 | 1 | 3 | 4 | _+9 => exact True.intro
  | 2 => exact GroupsReply.frame data (part 2 8 (by decide))
  | 5 => exact CqReply.frame data (part 5 12 (by decide))
  | 6 => exact SqReply.frame data (part 6 8 (by decide))
  | 7 => exact CqReply.frame data (part 7 12 (by decide))
  | 8 => exact SqReply.frame data (part 8 8 (by decide))

structure Inactive (d : Ena.Device) : Prop where
  read : d.ctrl.readRequest = none
  tail : d.ctrl.txTail = none
  pending : d.ctrl.txPending = []
  pool : d.ctrl.rxPool = []
  receive : d.ctrl.pendingRx = none

structure Pending (h : Nat) (d : Ena.Device) : Prop where
  head : d.adminHead = h
  clean : d.ctrl.failed = false
  tail : d.ctrl.adminTail = some (h+1)
  layout : LayoutAt h d

structure Finished (h : Nat) (d : Ena.Device) (m : Ram) : Prop where
  head : d.adminHead = h+1
  tail : d.ctrl.adminTail = none
  staged : LayoutAt h d ∨ LayoutAt (h+1) d
  result : d.ctrl.failed = false → LayoutAt (h+1) d ∧ payload h m

structure Tracking (h : Nat) (d : Ena.Device) (m : Ram) : Prop where
  inactive : Inactive d
  status : Pending h d ∨ Finished h d m

theorem LayoutAt.rxQueue (l : LayoutAt h d) (q : IoQueue) (eq : d.rx = some q) :
    q.cqBase = enaRxCqBase ∧ q.depth = 256 ∧ q.cqId = 1 ∧
      ∀ base, q.sqBase = some base → base = enaRxSqBase := by
  rw [l.rx, rxAt] at eq
  split at eq
  · contradiction
  split at eq
  · cases eq
    exact ⟨rfl,rfl,rfl,fun _ h => by cases h⟩
  · cases eq
    exact ⟨rfl,rfl,rfl,fun _ h => (Option.some.inj h).symm⟩

theorem LayoutAt.programmed (l : LayoutAt h d) (idle : Inactive d) :
    RxPost.Programmed d := by
  constructor
  · rw [idle.pool]
    intro _ _ mem
    contradiction
  · intro q eq
    exact ⟨(l.rxQueue q eq).1,(l.rxQueue q eq).2.1⟩

theorem LayoutAt.txGeometry (l : LayoutAt h d) (idle : Inactive d) :
    DmaRun.TxGeometry d := by
  refine ⟨?_,fun _ pending => (pending idle.pending).elim⟩
  intro q eq
  rw [l.tx, txAt] at eq
  split at eq
  · contradiction
  split at eq <;> cases eq <;> exact ⟨rfl,rfl⟩

theorem Tracking.staged (q : Tracking h d m) : LayoutAt h d ∨ LayoutAt (h+1) d :=
  q.status.elim (fun p => .inl p.layout) (fun f => f.staged)

theorem Tracking.programmed (q : Tracking h d m) : RxPost.Programmed d :=
  q.staged.elim (fun l => l.programmed q.inactive) (fun l => l.programmed q.inactive)

theorem Tracking.txGeometry (q : Tracking h d m) : DmaRun.TxGeometry d :=
  q.staged.elim (fun l => l.txGeometry q.inactive) (fun l => l.txGeometry q.inactive)

theorem Tracking.frame (q : Tracking h d m) (fr : Frame (Window enaAcqBase 2048) m n) : Tracking h d n := by
  refine ⟨q.inactive,q.status.imp_right fun f => ⟨f.head,f.tail,f.staged,fun ok => ?_⟩⟩
  exact ⟨(f.result ok).1,(f.result ok).2.frame fr⟩

theorem Tracking.clean (q : Tracking h d m) (head : d.adminHead = h+1)
    (ok : d.ctrl.failed = false) : LayoutAt (h+1) d ∧ payload h m := by
  rcases q.status with r | r
  · have := r.head
    omega
  · exact r.result ok

def events (d z : Ena.Device) : Ena.Device :=
  {d with ctrl := {d.ctrl with
    pendingEvents := z.ctrl.pendingEvents,
    produced := z.ctrl.produced, link := z.ctrl.link}}

theorem Tracking.events (q : Tracking h d m) (z : Ena.Device) :
    Tracking h (Admin.events d z) m := by
  have transfer {j} (l : LayoutAt j d) : LayoutAt j (Admin.events d z) :=
    ⟨l.ready,l.live,l.enabled,l.tx,l.rx,l.groups,l.rss,l.host,l.openAQ,l.extra,
      l.fresh,l.configured,l.latch,l.intact⟩
  have p := q.inactive
  refine ⟨⟨p.read,p.tail,p.pending,p.pool,p.receive⟩,?_⟩
  rcases q.status with r | r
  · exact .inl ⟨r.head,r.clean,r.tail,transfer r.layout⟩
  · exact .inr ⟨r.head,r.tail,r.staged.imp transfer transfer,
      fun ok => ⟨transfer (r.result ok).1,(r.result ok).2⟩⟩

end Kernel.Proofs.Direct.NicExec.Admin
