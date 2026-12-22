import Kernel.Proofs.ServiceTailAdmin
import Kernel.Proofs.ServiceTailRx

namespace Kernel.Proofs.Direct.Service
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

openEnaInternals

namespace Shadow
variable {cfg : Ena.Config} {m : Ram}

theorem control_stable (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) :
    Stable s (serviceControl s i) := by
  unfold serviceControl
  dsimp -zeta only [Id.run]
  extract_lets
  rename_i initial done send offer run old
  have send_ok {a : Kernel.Proofs.Checked.Ena.Step cfg m} (h : Stable s a) :
      Stable s (send () a) := by
    simp only [send,done,pure]
    split
    · rename_i data rest _
      split
      · rename_i valid
        simp only [Bool.and_eq_true] at valid
        have bound := dma_below (ring_inside valid.2 a.nic.ctrl.produced)
        have first := slice_size (ByteArray.mk data) 0 4
        have after := slice_size (ByteArray.mk data) 5 64
        apply h.trans
        apply Stage.stable
        apply Stage.ctrl
        apply Stage.scalar
        · apply Stage.bytes
          · apply Stage.bytes
            · exact .refl _
            · omega
          · omega
        · omega
      · exact h
    · exact h
  have offer_ok {a : Kernel.Proofs.Checked.Ena.Step cfg m} (h : Stable s a) :
      Stable s (offer () a) := by
    simp only [offer]
    split
    · rename_i event _
      apply Stable.branch
      · apply Stable.branch
        · exact send_ok (h.trans ((Stage.refl a).ctrl {a.nic.ctrl with
            pendingEvents := a.nic.ctrl.pendingEvents ++ [event.data]}).stable)
        · exact send_ok h
      · exact send_ok h
    · exact send_ok h
  have run_ok {a : Kernel.Proofs.Checked.Ena.Step cfg m} (h : Stable s a) :
      Stable s (run () a) := by
    simp only [run]
    split
    · apply Stable.branch
      · exact offer_ok (h.trans (((Stage.refl a).ctrl _).stable.trans (admin_stable _ _ _)))
      · exact offer_ok h
    · exact offer_ok h
  simp only [old,initial]
  split
  · apply Stable.branch
    · exact run_ok (((Stage.refl s).ctrl _).read_request _).stable
    · exact run_ok (.refl s)
  · exact run_ok (.refl s)

theorem deferred_stable (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) :
    Stable s (finishRx (serviceControl s i) i) :=
  (control_stable s i).trans ((Stage.refl _).pending i).stable

theorem deferred (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) :
    Progress s (finishRx (serviceControl s i) i) := (deferred_stable s i).progress

end Shadow

end Kernel.Proofs.Direct.Service
