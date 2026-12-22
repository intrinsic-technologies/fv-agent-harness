import Kernel.Proofs.DmaRunDataWrites

namespace Kernel.Proofs.Direct.EgressRun
open Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
set_option autoImplicit false

structure TxProgrammed (d : Ena.Device) : Prop where
  queue : ∀ q, d.tx = some q → q.cqBase = enaTxCqBase ∧ q.depth = 256
  latch : d.ctrl.txCqBase = enaTxCqBase ∧ d.ctrl.txDepth = 256
  stopped : d.ctrl.txSqDestroyed = true → d.ctrl.txTail = none

theorem TxProgrammed.geometry {d : Ena.Device} (h : TxProgrammed d) : DmaRun.TxGeometry d :=
  ⟨h.queue,fun _ _ => h.latch⟩

end Kernel.Proofs.Direct.EgressRun
