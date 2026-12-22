import Kernel.Proofs.ServiceTailStage
import Kernel.Proofs.ServicePair

namespace Kernel.Proofs.Direct.Service
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

openEnaInternals

namespace Shadow
variable {cfg : Ena.Config} {m : Ram} {s t : Kernel.Proofs.Checked.Ena.Step cfg m}

theorem Stage.fetch (h : Stage s t) : Upon (Stage s) (txOne t) := by
  simp only [txOne]
  apply Upon.input
  intro q _
  apply Upon.input
  rintro ⟨id,frame⟩ _
  exact .some ⟨h.bar,h.reset,h.head⟩

theorem Stage.notify (h : Stage s t) (tx : Bool) (tail : Nat) : Stage s (ioNotify t tx tail) := by
  simp only [ioNotify,Id.run,pure]
  split
  · split
    · exact h
    · split
      · split
        · exact Upon.loop (fun _ p => p.fetch) h _
        · exact h
      · repeat' first
          | with_reducible exact h
          | with_reducible exact (h.queue _ _).ctrl _
          | split
  · exact h

theorem Stage.completeTx (h : Stage s t) (ready : Bool) : Stage s (Kernel.Proofs.Checked.Ena.completeTx t ready) := by
  simp only [Kernel.Proofs.Checked.Ena.completeTx]
  split
  · exact h
  · split
    · rename_i v
      simp only [Bool.and_eq_true] at v
      have bound := dma_below (ring_inside v.2 t.nic.ctrl.txCompleted)
      apply Stage.ctrl
      apply Stage.byte
      · repeat' with_reducible apply Stage.scalar
        all_goals first | exact h | omega
      · omega
    · exact h

theorem Stage.tx (h : Stage s t) (i : Ena.Input) : Stage s (serviceTx t i) := by
  simp only [serviceTx]
  apply Stage.completeTx
  split
  · exact h
  · split
    · exact (h.ctrl _).notify _ _
    · exact h

theorem Stage.read_request (h : Stage s t) (value : Nat) :
    Stage s (readless t value) := by
  simp only [readless]
  split
  · rename_i hv
    simp only [Bool.and_eq_true] at hv
    have hb := dma_below hv.1
    repeat' with_reducible apply Stage.scalar
    all_goals first | exact h | omega
  · exact h

theorem Stage.rx_cq (h : Stage s t) {q : IoQueue} (c : RxCompletion) (d : Ena.Device)
    (live : liveRx cfg d q = true) (cq : q.cqLive = true) : Stage s (writeRxCq t q c) := by
  have valid : ringValid cfg q.cqBase q.depth 16 = true := by
    cases sq : q.sqBase <;> simp [liveRx,sq,cq] at live
    exact live.2
  have hb := dma_below (ring_inside valid q.head)
  dsimp only [writeRxCq]
  apply Stage.queue
  repeat' with_reducible apply Stage.scalar
  all_goals first | exact h | omega

theorem Stage.pending (h : Stage s t) (i : Ena.Input) : Stage s (finishRx t i) := by
  simp only [finishRx]
  split
  · split
    · rename_i hv
      simp only [Bool.and_eq_true] at hv
      exact (h.ctrl _).rx_cq _ _ hv.1.1.1.1.2 hv.1.1.1.1.1.2
    · exact h
  · exact h

end Shadow

end Kernel.Proofs.Direct.Service
