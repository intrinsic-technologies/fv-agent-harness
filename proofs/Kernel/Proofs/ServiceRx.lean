import Kernel.Proofs.ServicePair

namespace Kernel.Proofs.Direct.Service
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {cfg : Ena.Config} {m n : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m} {t : Kernel.Proofs.Checked.Ena.Step cfg n}

openEnaInternals

namespace Pair

theorem rx_cq (h : Pair s t) (q : IoQueue) (c : RxCompletion) :
    Pair (writeRxCq s q c) (writeRxCq t q c) := by
  dsimp only [writeRxCq]
  apply Pair.setQueue
  repeat' apply Pair.scalar
  exact h

theorem pending (h : Pair s t) (i : Ena.Input) :
    Pair (finishRx s i) (finishRx t i) := by
  simp only [finishRx,h.nic]
  split
  · split
    · exact (h.ctrl _).rx_cq _ _
    · exact h
  · exact h

theorem scratch (h : Pair s t) (w : RxWrite) :
    Pair (writeRxBuffer s w) (writeRxBuffer t w) := by
  simp only [writeRxBuffer,h.nic,Id.run,pure]
  split
  · exact h
  · split
    · split
      · split
        · exact h
        · exact h.bytes _ _ _
      · exact h
    · exact h

theorem fragment (h : Pair s t) (f : ByteArray) (first : Nat) (part : RxPart) (delay : Bool) :
    Both Pair (receivePart s f first part delay) (receivePart t f first part delay) := by
  simp only [receivePart,h.nic]
  apply Both.common
  intro q
  apply Both.common
  intro p
  apply Both.common
  intro _
  apply Both.common
  intro _
  split
  · exact .some ((h.bytes _ _ _).ctrl _)
  · split
    · exact .some ((h.bytes _ _ _).ctrl _)
    · split
      · exact .some ((h.bytes _ _ _).ctrl _)
      · exact .some (((h.bytes _ _ _).ctrl _).rx_cq _ _)

theorem fragments (h : Pair s t) (f : ByteArray) (parts : List RxPart) (delay : Bool) :
    Both Pair (receiveParts s f parts delay) (receiveParts t f parts delay) := by
  simp only [receiveParts,h.nic]
  apply Both.common
  intro _
  apply Both.bind (R := Tagged)
  · apply forIn_pair (h.tag 0)
    rintro part ⟨u,first⟩ ⟨v,next⟩ ⟨hs,he⟩
    change first = next at he
    subst next
    apply Both.common
    intro _
    apply (hs.fragment f first part delay).bind
    intro x y hxy
    exact .some (.yield (hxy.tag _))
  · rintro ⟨x,i⟩ ⟨y,j⟩ ⟨hr,he⟩
    change i = j at he
    subst j
    apply Both.common
    intro _
    exact .some hr

theorem marked (h : Pair s t) (f : ByteArray) :
    Pair { s with rxFrames := [f] } { t with rxFrames := [f] } :=
  ⟨h.nic,h.mmio,h.tx,rfl,h.log,h.support,h.mem⟩

theorem arrival (h : Pair s t) (i : Ena.Input) (f : ByteArray) :
    Both Pair (receive i s f) (receive i t f) := by
  simp only [receive,h.nic]
  apply Both.common
  intro _
  cases i.rxAction f with
  | ignore => exact .some h
  | bufferOnly first count =>
    apply Both.common
    intro _
    exact .some (h.scratch _)
  | deliver =>
    apply (h.fragment _ _ _ _).bind
    exact fun _ _ h' => .some (h'.marked f)
  | fragments parts =>
    apply (h.fragments _ parts _).bind
    exact fun _ _ h' => .some (h'.marked f)

end Pair

theorem asynchronous (d : Ena.Device) (frame : Option ByteArray) (i : Ena.Input)
    (h : Memory cfg m n) :
    Pair (Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg d m frame i) (Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg d n frame i) := by
  have scratch : Pair (i.rxWrites.foldl writeRxBuffer (start cfg d m))
      (i.rxWrites.foldl writeRxBuffer (start cfg d n)) :=
    List.foldl_rel (r := Pair) (Pair.begin_pair d h) (fun _ _ _ _ hs => hs.scratch _)
  unfold Kernel.Proofs.Checked.Ena.deliverAsyncRx
  cases frame with
  | none => exact scratch
  | some f => exact (scratch.arrival i f).getD scratch

end Kernel.Proofs.Direct.Service
