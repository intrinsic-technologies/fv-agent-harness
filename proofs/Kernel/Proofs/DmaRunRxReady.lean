import Kernel.Proofs.RxPostSelect

namespace Kernel.Proofs.Direct.DmaRun
open Kernel.Spec Kernel.Proofs.Checked.Ena
set_option autoImplicit false

structure RxReady (d : Ena.Device) : Prop extends RxPost.Programmed d where
  ids : ∀ c ∈ d.ctrl.pendingRx.toList ++ d.ctrl.rxBacklog, c.id < 32
  cqId : ∀ q, d.rx = some q → q.cqId = 1

theorem RxReady.empty {d : Ena.Device} (pool : d.ctrl.rxPool = []) (absent : d.rx = none)
    (pending : d.ctrl.pendingRx = none) (backlog : d.ctrl.rxBacklog = []) :
    RxReady d := by
  refine ⟨.empty pool absent,?_,?_⟩
  · simp [pending,backlog]
  · simp [absent]

end Kernel.Proofs.Direct.DmaRun
