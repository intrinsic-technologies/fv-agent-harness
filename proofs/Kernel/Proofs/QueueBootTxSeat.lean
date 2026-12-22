import Kernel.Proofs.NicExecCommandLayout
import Kernel.Proofs.NicBarControlStep
import Kernel.Proofs.EgressRunTxWords
import Kernel.Proofs.EgressRunTxProgrammed

namespace Kernel.Proofs.Direct
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

theorem NicExec.Admin.LayoutAt.txProgrammed {d : Ena.Device} (layout : NicExec.Admin.LayoutAt 10 d) :
    EgressRun.TxProgrammed d := by
  refine ⟨?_,layout.latch (by decide),?_⟩
  · intro q eq
    have queue : d.tx = some FlowCert.txSq := layout.tx
    rw [queue] at eq
    rw [← Option.some.inj eq]
    exact ⟨rfl,rfl⟩
  · intro destroyed
    rw [(layout.intact (by decide)).1] at destroyed
    contradiction

namespace NicBar

structure TxSeat (a : PlatformState) : Prop where
  queue : a.nic.dev.tx = some FlowCert.txSq
  words : EgressRun.TxWords a.cpu.external 0
  latch : a.nic.dev.ctrl.txCqBase = enaTxCqBase ∧ a.nic.dev.ctrl.txDepth = 256
  intact : a.nic.dev.ctrl.txSqDestroyed = false ∧ a.nic.dev.ctrl.txCqDestroyed = false

variable {x y : PlatformState}

theorem TxSeat.ofLayout (layout : NicExec.Admin.LayoutAt 10 x.nic.dev)
    (words : EgressRun.TxWords x.cpu.external 0) : TxSeat x :=
  ⟨layout.tx,words,layout.latch (by decide),layout.intact (by decide)⟩

theorem TxSeat.keep (seat : TxSeat x) (same : persistent y.nic.dev = persistent x.nic.dev)
    (fr : Frame EgressRun.TxIndices x.cpu.external y.cpu.external) : TxSeat y := by
  have tx := congrArg Ena.Device.tx same
  have base := congrArg (fun d : Ena.Device => d.ctrl.txCqBase) same
  have depth := congrArg (fun d : Ena.Device => d.ctrl.txDepth) same
  have sq := congrArg (fun d : Ena.Device => d.ctrl.txSqDestroyed) same
  have cq := congrArg (fun d : Ena.Device => d.ctrl.txCqDestroyed) same
  exact ⟨tx.trans seat.queue,seat.words.frame fr,
    ⟨base.trans seat.latch.1,depth.trans seat.latch.2⟩,
    ⟨sq.trans seat.intact.1,cq.trans seat.intact.2⟩⟩

end NicBar
end Kernel.Proofs.Direct
