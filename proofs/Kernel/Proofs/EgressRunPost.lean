import Kernel.Proofs.EgressRunControl
import Kernel.Proofs.EgressRunDescriptor

namespace Kernel.Proofs.Direct.EgressRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Spec.Execution
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
openEnaInternals

variable {cfg : Ena.Config} {m : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m} {d z : Ena.Device} {p : Nat}

def txBell (p : Nat) : MmioWriteEvent := ⟨Reg.txSqDb,((p + 1) % 65536).toUInt32⟩

def doorPost (d : Ena.Device) (p : Nat) : Ena.Device :=
  {d with ctrl := {d.ctrl with txTail := some ((p + 1) % 65536)}}

structure TxSlot (d : Ena.Device) (p : Nat) : Prop where
  queue : ∃ q, d.tx = some q ∧ q.sqBase = some enaTxSqBase ∧ q.cqBase = enaTxCqBase ∧
    q.depth = 256 ∧ q.head = p ∧ q.cqLive = true
  enabled : d.ctrl.txSqDestroyed = false
  tail : d.ctrl.txTail = none
  pending : d.ctrl.txPending = []
  completed : d.ctrl.txCompleted = p

theorem TxSlot.view (q : TxSlot d p) (same : txView z = txView d) : TxSlot z p := by
  have keep : TxSlot (txView d) p := ⟨q.queue,q.enabled,q.tail,q.pending,q.completed⟩
  rw [← same] at keep
  exact ⟨keep.queue,keep.enabled,keep.tail,keep.pending,keep.completed⟩

theorem TxSlot.posted (q : TxSlot d p) : ReadyToFetch (doorPost d p) p :=
  ⟨q.queue,q.enabled,rfl,q.pending,q.completed⟩

private theorem resting (p : Nat) : advance p (p % 65536) 256 = some 0 := by
  simp [advance,Nat.mod_lt _ (by decide : 0 < 65536),guard]

theorem TxSlot.capture (h : TxSlot s.nic p) (run : s.nic.resetting = false)
    (rss : s.nic.ctrl.rss = true) : (handle s (txBell p)).nic = doorPost s.nic p := by
  obtain ⟨q,tx,sq,_,depth,head,live⟩ := h.queue
  have _ := rss
  have val : (txBell p).value.toNat = (p+1)%65536 := by
    change ((p+1)%65536)%4294967296 = _
    omega
  have safe : ((txBell p).offset == Reg.devCtl) = false := rfl
  have rd : ((txBell p).offset == Reg.mmioRead) = false := rfl
  have aq : ((txBell p).offset == Reg.aqDb) = false := rfl
  have ae : ((txBell p).offset == Reg.aenqHead) = false := rfl
  have rx : ((txBell p).offset == Reg.rxSqDb) = false := rfl
  simp only [handle,safe,rd,aq,ae,rx,setReg,RunService.field_nic,run,tx,sq,live,
    Bool.false_eq_true,↓reduceIte,Option.isNone_some,Bool.not_true,Bool.false_or,Option.getD,
    h.enabled,h.tail,h.pending,depth,head,val,resting,advance_one,withCtrl,doorPost]
  rfl

theorem prepared_idle (i : Ena.Input) (eq : (captured cfg d m).nic = z)
    (read : z.ctrl.readRequest = none) (empty : z.ctrl.adminTail = none) :
    txView (prepared cfg d m i).nic = txView z := by
  rw [prepared_view i (by rw [eq,read])]
  simp only [adminPart,eq,empty]

theorem prepared_quiet (i : Ena.Input) (events : barEvents cfg m = [])
    (read : d.ctrl.readRequest = none) (empty : d.ctrl.adminTail = none) :
    txView (prepared cfg d m i).nic = txView d := by
  refine prepared_idle i ?_ read empty
  unfold captured
  rw [events]
  rfl

theorem TxSlot.issue (h : TxSlot d p) (i : Ena.Input)
    (run : d.resetting = false) (rss : d.ctrl.rss = true)
    (read : d.ctrl.readRequest = none) (empty : d.ctrl.adminTail = none)
    (bell : barEvents cfg m = [txBell p]) : ReadyToFetch (prepared cfg d m i).nic p := by
  have sent : (captured cfg d m).nic = doorPost d p := by
    unfold captured
    rw [bell]
    exact TxSlot.capture (s := beginStep cfg d m) h run rss
  exact h.posted.view (prepared_idle i sent read empty)

end Kernel.Proofs.Direct.EgressRun
