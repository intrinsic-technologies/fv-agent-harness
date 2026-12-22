import Kernel.Proofs.DmaRunFetch
import Kernel.Proofs.DmaRunServiceTargets

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open scoped Service
open Service.Shadow (Upon)
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {cfg : Ena.Config} {m : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m} {d : Ena.Device}

private theorem tx_one (h : nonTx s.nic = d) :
    Upon (fun a : Kernel.Proofs.Checked.Ena.Step cfg m => nonTx a.nic = d) (txOne s) := by
  simp only [txOne]
  apply Upon.input
  intro q _
  apply Upon.input
  rintro ⟨id,frame⟩ _
  exact .some h

private theorem tx_post (h : nonTx s.nic = d) (tail : Nat) :
    nonTx (ioNotify s true tail).nic = d := by
  simp only [ioNotify,Id.run,pure,↓reduceIte]
  split
  · split
    · exact h
    · split
      · exact Upon.loop (P := fun a : Kernel.Proofs.Checked.Ena.Step cfg m => nonTx a.nic = d)
          (fun _ ht => tx_one ht) h _
      · exact h
  · exact h

theorem tx_stable (s : Kernel.Proofs.Checked.Ena.Step cfg m) (_dma : cfg.dma = c6iMetalLayout.nicDma) (i : Ena.Input) :
    nonTx (serviceTx s i).nic = nonTx s.nic := by
  have pre : nonTx (fetch s i).nic = nonTx s.nic := by
    unfold fetch
    split
    · rfl
    · split
      · exact tx_post (s := withCtrl s {s.nic.ctrl with txTail := none}) rfl _
      · rfl
  change nonTx (completeTx (fetch s i) i.txReady).nic = nonTx s.nic
  rcases completion_state (fetch s i) i.txReady with same | ⟨_,_,_,out⟩
  · rw [same]
    exact pre
  · rw [out]
    exact pre

end Kernel.Proofs.Direct.DmaRun
