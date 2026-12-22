import Kernel.Proofs.DmaRunBeforeTx
import Kernel.Proofs.DmaRunTxStable
import Kernel.Proofs.DmaRunAsyncFrame

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {cfg : Ena.Config} {m : Ram} {d : Ena.Device} {tail : Nat}

theorem async_above (i : Ena.Input) (f : Option ByteArray) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (d : Ena.Device) (m : Ram) (targets : RxPost.Targets cfg d) :
    ∀ w ∈ (Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg d m f i).journal, Above w := by
  intro w hx
  have bound := async_writes dma targets hx
  unfold Above
  omega

theorem pending_above (i : Ena.Input) (f : Option ByteArray) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (read : d.ctrl.readRequest = none) (groups : d.ctrl.groups = 0) (head : 11 ≤ d.adminHead)
    (events : ∀ e ∈ barEvents cfg m, Door e)
    (live : let io := applyBar0Writes cfg d m i
            (Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg io.nic io.ram f i).nic.ctrl.adminTail = some tail)
    (pending : TeardownPending (captureStep cfg d m)) (targets : ServiceTargets cfg d m i) :
    ∀ x ∈ Kernel.Proofs.Checked.Ena.deviceJournal cfg d m f i, Above x := by
  let io := applyBar0Writes cfg d m i
  let pre := prepareService cfg d m i (barEvents cfg m)
  obtain ⟨safe,h⟩ := watch i dma read groups head events pending targets.prepare
  have rx : (Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg io.nic io.ram f i).nic.ctrl.adminTail =
      io.nic.ctrl.adminTail :=
    congrArg (fun x => x.ctrl.adminTail) (async_frame cfg io.nic io.ram f i).same
  have tx : io.nic.ctrl.adminTail = pre.nic.ctrl.adminTail :=
    congrArg (fun x => x.ctrl.adminTail) (tx_stable pre dma i)
  have before : pre.nic.ctrl.adminTail = some tail := tx.symm.trans (rx.symm.trans live)
  have go : safe := h.dev.pending (by change pre.nic.ctrl.adminTail.isSome = true; rw [before]; rfl)
  obtain ⟨ws,log,bound⟩ := transmit_writes pre i dma targets.tx
  intro x hx
  rcases List.mem_append.mp hx with front | after
  · change x ∈ (serviceTx pre i).journal at front
    rw [log] at front
    rcases List.mem_append.mp front with old | sent
    · exact (h.log x (List.mem_reverse.mp old)).2 go
    · exact (bound x sent).1
  · exact async_above i f dma io.nic io.ram targets.asyncRx x after

theorem pending_clear {e : PlatformEnv} {a b : PlatformState} {o : StepObs}
    (step : Kernel.Proofs.Checked.Platform.step e a = .next b o) (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma)
    (read : a.nic.dev.ctrl.readRequest = none) (groups : a.nic.dev.ctrl.groups = 0)
    (head : 11 ≤ a.nic.dev.adminHead) (events : ∀ ev ∈ o.mmioWrites, Door ev)
    (live : b.nic.dev.ctrl.adminTail = some tail) (cmd : DestroyCommand)
    (ret : retiredMemory e a = some m)
    (pending : TeardownPending (captureStep a.nic.cfg a.nic.dev m))
    (targets : ServiceTargets a.nic.cfg a.nic.dev m (e.nicInput a.stepNum)) :
    ∀ x ∈ o.deviceJournal, ¬ Dma.within x (enaAcqBase + 64*cmd.index) 64 := by
  obtain ⟨t,bus,rfl,rfl⟩ := retired_iff.mp step
  have eq : m = t.external.ram := Option.some.inj (ret.symm.trans bus.ram)
  subst m
  have stores := pending_above (m := t.external.ram) (e.nicInput a.stepNum) (e.rxFrames a.stepNum)
    dma read groups head events live pending targets
  intro x hx inside
  have lo : 0x1603000 ≤ x.addr.toNat := stores x hx
  have hi : x.addr.toNat < 0x1602000 + 64*cmd.index + 64 := inside.2
  cases cmd <;> simp only [DestroyCommand.index] at hi <;> omega

end Kernel.Proofs.Direct.DmaRun
