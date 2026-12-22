import Kernel.Proofs.DmaRunRxReady
import Kernel.Proofs.DmaRunDataWrites
import Kernel.Proofs.NicBarConfigBytes

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
set_option autoImplicit false

structure UserReady (cfg : Ena.Config) (d : Ena.Device) (m : Ram) : Prop where
  rx : RxReady d
  tx : TxGeometry d
  admin : d.ctrl.adminTail ≠ none → NicBar.AdminRegs cfg m
  event : d.ctrl.pendingEvents ≠ [] → NicBar.AenqRegs cfg m
  latch : d.ctrl.txPending ≠ [] → d.ctrl.txCqBase = enaTxCqBase ∧ d.ctrl.txDepth = 256
  stopped : d.ctrl.adminTail ≠ none → d.ctrl.txSqDestroyed = true → d.ctrl.txTail = none

variable {cfg : Ena.Config} {d : Ena.Device} {m n : Ram}

theorem UserReady.empty (rx : RxReady d) (tx : d.tx = none)
    (pending : d.ctrl.txPending = []) (admin : d.ctrl.adminTail = none)
    (event : d.ctrl.pendingEvents = []) : UserReady cfg d m := by
  refine ⟨rx,⟨?_,fun _ ne => (ne pending).elim⟩,fun live => (live admin).elim,
    fun live => (live event).elim,fun live => (live pending).elim,fun live => (live admin).elim⟩
  simp [tx]

theorem UserReady.frame (h : UserReady cfg d m) (fr : Frame NicBar.ConfigBytes m n) :
    UserReady cfg d n :=
  ⟨h.rx,h.tx,fun live => (h.admin live).keep fr,fun live => (h.event live).keep fr,h.latch,h.stopped⟩

end Kernel.Proofs.Direct.DmaRun
