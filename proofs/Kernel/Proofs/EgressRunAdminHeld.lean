import Kernel.Proofs.EgressRunControl
import Kernel.Proofs.DmaRunAdmin

namespace Kernel.Proofs.Direct.EgressRun
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena
open scoped Service
set_option autoImplicit false
openEnaInternals

variable {cfg : Ena.Config} {m : Ram}

theorem admin_held (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input)
    (dma : cfg.dma = Kernel.Spec.Layout.c6iMetalLayout.nicDma)
    (late : ∀ t, s.nic.ctrl.adminTail = some t →
      DmaRun.TeardownAt (withCtrl s {s.nic.ctrl with adminTail := none}) t) :
    DmaRun.TxHeld s.nic (adminPart s i).nic := by
  unfold adminPart
  split
  · exact .refl _
  · rename_i t live
    split
    · let a := withCtrl s {s.nic.ctrl with adminTail := none}
      have same : DmaRun.TxHeld s.nic a.nic := ⟨rfl,rfl,fun _ e => ⟨e,rfl⟩⟩
      exact same.trans (DmaRun.teardown_held a i t dma (late t live)).held
    · exact .refl _

end Kernel.Proofs.Direct.EgressRun
