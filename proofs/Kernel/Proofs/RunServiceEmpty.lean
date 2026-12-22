import Kernel.Proofs.RunServiceRxEmpty
import Kernel.Proofs.RunServiceCapture
import Kernel.Proofs.FlowCertAdminQuiet
import Kernel.Proofs.NicBarRxRing
import Kernel.Proofs.ByteFrame

namespace Kernel.Proofs.Direct
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Platform Kernel.Spec.Execution
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

openEnaInternals

namespace RunService

structure UnpostedRx (d : Ena.Device) : Prop where
  queue : d.rx = some NicBar.firstRx
  pool : d.ctrl.rxPool = []
  pending : d.ctrl.pendingRx = none
  backlog : d.ctrl.rxBacklog = []

variable {cfg : Ena.Config} {m : Ram} {s t : Kernel.Proofs.Checked.Ena.Step cfg m} {d : Ena.Device}

theorem Stable.unposted (a : Stable s t) (empty : UnpostedRx s.nic) : UnpostedRx t.nic :=
  ⟨a.queue _ empty.queue rfl,a.pool.trans empty.pool,a.pending.trans empty.pending,
   a.backlog.trans empty.backlog⟩

theorem Stable.before_post (a : Stable s t) (dma : cfg.dma = Kernel.Spec.Layout.c6iMetalLayout.nicDma)
    (empty : UnpostedRx s.nic) (i : Ena.Input) (safe : ControlSafe t i) :
    Stable s (finishRx (serviceControl t i) i) := by
  have ctl := a.control dma i safe
  simp only [finishRx,(ctl.unposted empty).pending]
  exact ctl

theorem UnpostedRx.io (empty : UnpostedRx d) (dma : cfg.dma = Kernel.Spec.Layout.c6iMetalLayout.nicDma)
    (events : Ordinary (barEvents cfg m)) (i : Ena.Input) (safe : IoSafe cfg d m i) :
    Stable (beginStep cfg d m) (applyBar0Writes cfg d m i) := by
  have kept := ((ordinary d events).before_post dma empty i safe.control).repair.transmit dma i safe.tx
  exact ⟨kept.queue,kept.pool,kept.pending,kept.backlog,kept.enabled,kept.mem⟩

theorem before_deliver (e : PlatformEnv) {x : PlatformState} (t : BusCpu)
    (dma : x.nic.cfg.dma = Kernel.Spec.Layout.c6iMetalLayout.nicDma) (empty : UnpostedRx x.nic.dev)
    (enabled : Enabled x.nic.dev) (events : Ordinary (barEvents x.nic.cfg t.external.ram))
    (programmed : Programmed x.nic.cfg (handled x.nic.cfg x.nic.dev t.external.ram).nic
      (handled x.nic.cfg x.nic.dev t.external.ram).ram) :
    let y := (complete e x t).1
    UnpostedRx y.nic.dev ∧ Enabled y.nic.dev ∧
      Frame (Window 0x1605000 8192) t.external.ram y.cpu.external ∧
      Programmed y.nic.cfg y.nic.dev y.cpu.external := by
  let i := e.nicInput x.stepNum
  let io := applyBar0Writes x.nic.cfg x.nic.dev t.external.ram i
  let rx := Kernel.Proofs.Checked.Ena.deliverAsyncRx x.nic.cfg io.nic io.ram (e.rxFrames x.stepNum) i
  let a := handled x.nic.cfg x.nic.dev t.external.ram
  have ord := ordinary x.nic.dev events
  have ids : RxId a.nic := by
    intro q hq
    obtain rfl := Option.some.inj (hq.symm.trans (ord.unposted empty).queue)
    rfl
  have ctl : ControlSafe a i := programmed.control ids i
  have after := (ord.control dma i ctl).unposted empty
  have pr : NicBar.RxEmpty (serviceControl a i).nic :=
    ⟨after.queue,after.pool,after.pending,after.backlog⟩
  have targets : DmaRun.ServiceTargets x.nic.cfg x.nic.dev t.external.ram i :=
    .ofControl dma ctl.targets ctl.programmedTx.geometry pr.programmed
  have stable := empty.io dma events i ctl.io
  have ok : UnpostedRx io.nic := stable.unposted empty
  have same : rx = beginStep x.nic.cfg io.nic io.ram := rx_empty_async ok.pool _ _ _ _
  have sq : Frame DmaRun.InputByte t.external.ram rx.ram :=
    (DmaRun.service_inputs dma targets (e.rxFrames x.stepNum)).2
  refine ⟨?_,?_,?_,programmed.afterService dma i (e.rxFrames x.stepNum) ids targets⟩
  · change UnpostedRx rx.nic
    rw [same]
    exact ok
  · change Enabled rx.nic
    rw [same]
    exact stable.enabled enabled
  change Frame _ t.external.ram rx.ram
  rw [same] at sq ⊢
  intro p hp
  unfold Window at hp
  by_cases cq : p.toNat < 0x1606000
  · exact stable.mem p (.inl (by omega))
  · exact sq p (.inr (.inr (.inl (by omega))))

theorem before_post (e : PlatformEnv) {x : PlatformState} (t : BusCpu)
    (dma : x.nic.cfg.dma = Kernel.Spec.Layout.c6iMetalLayout.nicDma) (empty : UnpostedRx x.nic.dev)
    (enabled : Enabled x.nic.dev) (quiet : barEvents x.nic.cfg t.external.ram = [])
    (idle : DmaRun.BootIdle x.nic.dev)
    (programmed : Programmed x.nic.cfg x.nic.dev t.external.ram) :
    let y := (complete e x t).1
    UnpostedRx y.nic.dev ∧ Enabled y.nic.dev ∧
      Frame (Window 0x1605000 8192) t.external.ram y.cpu.external ∧
      DmaRun.BootIdle y.nic.dev ∧ Programmed y.nic.cfg y.nic.dev y.cpu.external := by
  let i := e.nicInput x.stepNum
  let io := applyBar0Writes x.nic.cfg x.nic.dev t.external.ram i
  have no : Ordinary (barEvents x.nic.cfg t.external.ram) := by
    rw [quiet]; intro _ hit; contradiction
  have cap := programmed.capture (fun u hu => (no u hu).1)
    (by rw [quiet]; intro _ hit; contradiction)
    (by rw [quiet]; intro _ hit; contradiction)
  obtain ⟨ready,on,kept,prog⟩ := before_deliver e t dma empty enabled no cap
  refine ⟨ready,on,kept,?_,prog⟩
  have post := (FlowCert.quietAdminIo x.nic.cfg x.nic.dev t.external.ram i dma quiet idle
    programmed.aenq (.inl ⟨empty.pool,empty.pending⟩)).1
  have ids : RxId (handled x.nic.cfg x.nic.dev t.external.ram).nic := by
    intro q hq
    obtain rfl := Option.some.inj (hq.symm.trans ((ordinary x.nic.dev no).unposted empty).queue)
    rfl
  have safe := (cap.control (s := handled x.nic.cfg x.nic.dev t.external.ram) ids i).io
  have pool : io.nic.ctrl.rxPool = [] := ((empty.io dma no i safe).unposted empty).pool
  change DmaRun.BootIdle (Kernel.Proofs.Checked.Ena.deliverAsyncRx x.nic.cfg io.nic io.ram (e.rxFrames x.stepNum) i).nic
  rw [rx_empty_async pool]
  exact post

end RunService
end Kernel.Proofs.Direct
