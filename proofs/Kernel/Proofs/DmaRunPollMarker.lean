import Kernel.Proofs.DmaRunAcqStep
import Kernel.Proofs.FlowCertNoticeNotify

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open NicAdmin (slot)
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
openEnaInternals

variable {cfg : Ena.Config} {m n : Ram} {s t : Kernel.Proofs.Checked.Ena.Step cfg m} {i : Ena.Input}
  {d z : Ena.Device} {h : Nat}

theorem markerIn (q : Nat) : Inside (Window (slot q) 64) (bump (slot q) + bump 3) 1 := by
  have inside := acq_inside q 3 1 (by decide)
  refine ⟨inside.1,inside.2.1,?_⟩
  have hi : slot q + 64 ≤ 0x1602800 := (NicAdmin.slot_range q).2
  rw [bump_add]
  unfold Window bump
  rw [addr_nat (by omega)]
  intro p lo up
  omega

theorem Marker.framedSlot (mark : Marker h m) (fr : Frame (Window (slot h) 64) m n) :
    Marker h n :=
  (fr.load (n := 8) (markerIn h)).trans mark

private theorem Marker.notify_slot (mark : Marker h s.ram) (event : Notifying s i t)
    (ne : h % 32 ≠ s.nic.adminHead % 32) (target : AcqTarget s)
    (next : SingleAdmin s.nic) : Marker h t.ram := by
  rcases event with rfl | ⟨tail,live,_,rfl⟩
  · exact mark
  obtain ⟨base,depth⟩ := target.resolve_left (by simp [live])
  let u := withCtrl s {s.nic.ctrl with adminTail := none}
  rw [next tail live]
  exact mark.framedSlot ((FlowCert.noticeNext u i base depth rfl).slotFrame ne)

theorem Marker.notify (mark : Marker h s.ram) (_dma : cfg.dma = c6iMetalLayout.nicDma)
    (event : Notifying s i t) (lt : s.nic.adminHead < h) (bound : h < 32)
    (target : AcqTarget s) (next : SingleAdmin s.nic) : Marker h t.ram := by
  refine mark.notify_slot event ?_ target next
  rw [Nat.mod_eq_of_lt bound,Nat.mod_eq_of_lt (Nat.lt_trans lt bound)]
  omega

theorem Marker.service (mark : Marker h m) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (input : Ena.Input) (f : Option ByteArray) (lt : d.adminHead < h) (bound : h < 32)
    (targets : ServiceTargets cfg d m input) (next : SingleAdmin (captureStep cfg d m).nic) :
    let io := applyBar0Writes cfg d m input
    Marker h (Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg io.nic io.ram f input).ram := by
  obtain ⟨a,t,le,view,before,event,_,after,_,_,target⟩ := acq_tick dma input f d m targets
  exact ((mark.frame before).notify dma event (Nat.lt_of_le_of_lt le lt) bound target
    (next.view view)).frame after

theorem Marker.later (mark : Marker h m) (step : AcqStep d m z n)
    (lt : d.adminHead < h) (bound : h < 32) (next : SingleAdmin d) : Marker h n := by
  obtain ⟨_,_,a,t,dma,view,before,event,_,after,_,target,_⟩ := step
  have head := congrArg Ena.Device.adminHead view
  change a.nic.adminHead = d.adminHead at head
  exact ((mark.frame before).notify dma event (by rw [head]; exact lt) bound target
    (next.view view)).frame after

theorem Marker.next (p : Poll h d m) (mk : Marker (h+1) m) (st : AcqStep d m z n)
    (one : SingleAdmin d) : Marker (h+1) n := by
  rcases p with ⟨head,_,_⟩ | answer
  · obtain ⟨_,_,a,t,_,view,before,event,_,after,_,target,_⟩ := st
    have idx : a.nic.adminHead = h := (congrArg Ena.Device.adminHead view).trans head
    refine ((mk.frame before).notify_slot event ?_ target (one.view view)).frame after
    rw [idx]
    omega
  · exact mk.frame (answer.step st).2

end Kernel.Proofs.Direct.DmaRun
