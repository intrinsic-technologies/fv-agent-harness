import Kernel.Proofs.RunServiceFields
import Kernel.Proofs.ServiceTailStage

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena
open scoped Service
open Service.Shadow (Upon)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

openEnaInternals

variable {cfg : Ena.Config} {m : Ram} {d x : Ena.Device} {s t : Kernel.Proofs.Checked.Ena.Step cfg m}

structure Async (d x : Ena.Device) : Prop where
  other : { x with rx := d.rx, ctrl := { x.ctrl with
    pendingRx := d.ctrl.pendingRx, rxBacklog := d.ctrl.rxBacklog, rxPool := d.ctrl.rxPool } } = d
  queue : ∀ q, d.rx = some q → ∃ n, q.head ≤ n ∧ x.rx = some {q with head := n}
  absent : d.rx = none → x.rx = none

theorem Async.refl (d : Ena.Device) : Async d d :=
  ⟨rfl,fun q h => ⟨q.head,Nat.le_refl _,h⟩,id⟩

theorem cq_nic (s : Kernel.Proofs.Checked.Ena.Step cfg m) (q : IoQueue) (c : RxCompletion) :
    (writeRxCq s q c).nic = {s.nic with rx := some {q with head := q.head + 1}} := by
  simp only [writeRxCq,withQueue,field_nic]
  rfl

theorem scratch_nic (s : Kernel.Proofs.Checked.Ena.Step cfg m) (w : RxWrite) :
    (writeRxBuffer s w).nic = s.nic := by
  simp only [writeRxBuffer,Id.run,pure]
  split
  · rfl
  · split
    · split
      · split
        · rfl
        · exact bytes_nic _ _ _ _
      · rfl
    · rfl

theorem scratches_nic (s : Kernel.Proofs.Checked.Ena.Step cfg m) (ws : List RxWrite) :
    (ws.foldl writeRxBuffer s).nic = s.nic := by
  apply List.foldlRecOn (motive := fun t : Kernel.Proofs.Checked.Ena.Step cfg m => t.nic = s.nic) _ _ rfl
  intro t h w _
  exact (scratch_nic t w).trans h

theorem Async.advance (h : Async d x) {q : IoQueue} (hq : x.rx = some q) :
    Async d {x with rx := some {q with head := q.head + 1}} := by
  refine ⟨h.other,?_,?_⟩
  · intro start hs
    obtain ⟨n,lo,eq⟩ := h.queue start hs
    obtain rfl := Option.some.inj (hq.symm.trans eq)
    exact ⟨n+1,Nat.le_succ_of_le lo,rfl⟩
  · intro no
    rw [h.absent no] at hq
    contradiction

theorem Async.part (h : Async d s.nic) (f : ByteArray) (first : Nat) (p : RxPart) (delay : Bool) :
    Upon (fun u => Async d u.nic) (receivePart s f first p delay) := by
  simp only [receivePart]
  apply Upon.input
  intro q hq
  apply Upon.input
  intro post _
  apply Upon.checked
  intro _
  apply Upon.checked
  intro _
  by_cases live : (!q.cqLive) = true
  · rw [ite_eq_left live]
    apply Upon.some
    simp only [withCtrl,bytes_nic]
    exact ⟨h.other,h.queue,h.absent⟩
  rw [ite_eq_right live]
  split
  · apply Upon.some
    simp only [withCtrl,bytes_nic]
    exact ⟨h.other,h.queue,h.absent⟩
  · split
    · apply Upon.some
      simp only [withCtrl,bytes_nic]
      exact ⟨h.other,h.queue,h.absent⟩
    · apply Upon.some
      rw [cq_nic]
      simp only [withCtrl,bytes_nic]
      have next := h.advance hq
      exact ⟨next.other,next.queue,next.absent⟩

theorem Async.parts (h : Async d s.nic) (f : ByteArray) (ps : List RxPart) (delay : Bool) :
    Upon (fun u => Async d u.nic) (receiveParts s f ps delay) := by
  simp only [receiveParts]
  apply Upon.checked
  intro _
  apply Upon.bind (P := fun y : Kernel.Proofs.Checked.Ena.Step cfg m × Nat => Async d y.1.nic)
  · apply Upon.each (P := fun y : Kernel.Proofs.Checked.Ena.Step cfg m × Nat => Async d y.1.nic) (a := (s,0)) h
    rintro p ⟨u,j⟩ hu
    apply Upon.checked
    intro _
    apply (Async.part (s := u) hu f j p delay).bind
    intro t ht
    exact .some (.yield ht)
  · rintro ⟨u,j⟩ hu
    apply Upon.checked
    intro _
    exact .some hu

theorem Async.arrival (h : Async d s.nic) (i : Ena.Input) (f : ByteArray) :
    Upon (fun u => Async d u.nic) (receive i s f) := by
  simp only [receive]
  apply Upon.checked
  intro _
  cases i.rxAction f with
  | ignore => exact .some h
  | bufferOnly first count =>
    apply Upon.checked
    intro _
    apply Upon.some
    rw [scratch_nic]
    exact h
  | deliver =>
    apply (h.part f 0 _ _).bind
    exact fun _ hu => .some hu
  | fragments parts =>
    apply (h.parts f parts _).bind
    exact fun _ hu => .some hu

theorem async (cfg : Ena.Config) (d : Ena.Device) (m : Ram) (f : Option ByteArray) (i : Ena.Input) :
    Async d (Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg d m f i).nic := by
  have scratch : Async d (i.rxWrites.foldl writeRxBuffer (start cfg d m)).nic := by
    rw [scratches_nic]
    exact .refl d
  unfold Kernel.Proofs.Checked.Ena.deliverAsyncRx
  cases f with
  | none => exact scratch
  | some frame => exact (scratch.arrival i frame).getD scratch

end Kernel.Proofs.Direct.RunService
