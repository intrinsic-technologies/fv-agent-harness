import Kernel.Proofs.ServiceTailTx

namespace Kernel.Proofs.Direct.Service
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

openEnaInternals

namespace Shadow
variable {cfg : Ena.Config} {m : Ram} {s t : Kernel.Proofs.Checked.Ena.Step cfg m}

theorem posted (cfg : Ena.Config) (d : Ena.Device) (q : IoQueue) (rank : Nat) :
    Upon (fun p : RxPost => liveRx cfg d q = true ∧ cfg.inDma (RxPost.addr p) (RxPost.bufLen p) = true)
      (selectPost cfg d q rank) := by
  simp only [selectPost]
  apply Upon.checked
  intro live
  apply Upon.input
  rintro ⟨pos,data⟩ _
  apply Upon.checked
  intro _
  apply Upon.checked
  intro valid
  apply Upon.checked
  intro _
  simp only [Bool.and_eq_true] at valid
  exact .some ⟨live,valid.2⟩

theorem slice_size (f : ByteArray) (lo hi : Nat) :
    (f.extract lo hi).size ≤ hi - lo := by
  simp only [ByteArray.size_extract]
  omega

theorem Stage.scratch (h : Stage s t) (w : RxWrite) : Stage s (writeRxBuffer t w) := by
  simp only [writeRxBuffer,Id.run,pure]
  split
  · exact h
  · split
    · split
      · rename_i p hp
        split
        · exact h
        · have hb := dma_below ((posted _ _ _ _).out hp).2
          exact h.bytes _ _ (by omega)
      · exact h
    · exact h

theorem Stage.fragment (h : Stage s t) (f : ByteArray) (first : Nat)
    (part : RxPart) (delay : Bool) :
    Upon (Stage s) (receivePart t f first part delay) := by
  simp only [receivePart]
  apply Upon.input
  intro q _
  apply (posted _ _ _ _).bind
  intro p valid
  apply Upon.checked
  intro size
  apply Upon.checked
  intro _
  have data : (RxPost.addr p) + part.metadata.offset.toNat +
      (f.extract first (first + part.len)).size ≤ enaBarLo := by
    have hb := dma_below valid.2
    have hl := slice_size f first (first + part.len)
    simp only [Bool.and_eq_true,decide_eq_true_eq] at size
    omega
  split
  · exact .some ((h.bytes _ _ data).ctrl _)
  · rename_i cq
    have live : q.cqLive = true := by simpa using cq
    split
    · exact .some ((h.bytes _ _ data).ctrl _)
    · split
      · exact .some ((h.bytes _ _ data).ctrl _)
      · apply Upon.some
        apply Stage.rx_cq _ _ _ valid.1 live
        apply Stage.ctrl
        exact h.bytes _ _ data

theorem Stage.fragments (h : Stage s t) (f : ByteArray) (parts : List RxPart)
    (delay : Bool) : Upon (Stage s) (receiveParts t f parts delay) := by
  simp only [receiveParts]
  apply Upon.checked
  intro _
  apply Upon.bind (P := fun x : Kernel.Proofs.Checked.Ena.Step cfg m × Nat => Stage s x.1)
  · apply Upon.each (P := fun x : Kernel.Proofs.Checked.Ena.Step cfg m × Nat => Stage s x.1) (a := (t,0)) h
    rintro part ⟨u,first⟩ hu
    apply Upon.checked
    intro _
    apply (hu.fragment f first part delay).bind
    intro y hy
    exact .some (.yield hy)
  · rintro ⟨x,i⟩ hx
    apply Upon.checked
    intro _
    exact .some hx

theorem Stage.marked (h : Stage s t) (f : ByteArray) : Stage s { t with rxFrames := [f] } :=
  ⟨h.bar,h.reset,h.head⟩

theorem Stage.arrival (h : Stage s t) (i : Ena.Input) (f : ByteArray) :
    Upon (Stage s) (receive i t f) := by
  simp only [receive]
  apply Upon.checked
  intro _
  cases i.rxAction f with
  | ignore => exact .some h
  | bufferOnly first count =>
    apply Upon.checked
    intro _
    exact .some (h.scratch _)
  | deliver =>
    apply (h.fragment _ _ _ _).bind
    exact fun _ hy => .some (hy.marked f)
  | fragments parts =>
    apply (h.fragments _ parts _).bind
    exact fun _ hy => .some (hy.marked f)

theorem autonomous (cfg : Ena.Config) (d : Ena.Device) (m : Ram) (frame : Option ByteArray)
    (i : Ena.Input) :
    Stage (beginStep cfg d m) (Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg d m frame i) := by
  have scratch (s t : Kernel.Proofs.Checked.Ena.Step cfg m) (h : Stage s t) (ws : List RxWrite) :
      Stage s (ws.foldl writeRxBuffer t) := by
    induction ws generalizing t with
    | nil => exact h
    | cons x xs ih => exact ih _ (h.scratch x)
  have initial := scratch _ _ (Stage.refl (beginStep cfg d m)) i.rxWrites
  unfold Kernel.Proofs.Checked.Ena.deliverAsyncRx
  cases frame with
  | none => exact initial
  | some f => exact (initial.arrival i f).getD initial

end Shadow

end Kernel.Proofs.Direct.Service
