import Kernel.Proofs.NicExecCommandEdge
import Kernel.Proofs.RunServiceRxEmpty

namespace Kernel.Proofs.Direct.NicExec
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open NicBar (ConfigBytes AdminRegs AenqRegs)
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

structure NoBuffers (x : PlatformState) : Prop where
  dma : x.nic.cfg.dma = c6iMetalLayout.nicDma
  pool : x.nic.dev.ctrl.rxPool = []
  pending : x.nic.dev.ctrl.pendingRx = none
  admin : AdminRegs x.nic.cfg x.cpu.external
  aenq : AenqRegs x.nic.cfg x.cpu.external
  read : x.nic.dev.ctrl.readRequest = none
  tail : x.nic.dev.ctrl.txTail = none
  txPending : x.nic.dev.ctrl.txPending = []

def PrePostByte (p : Addr) : Prop :=
  ¬ (DmaRun.BarStore p.toNat ∨ DmaRun.ControlStore p.toNat)

theorem PrePostByte.rx {p : Addr} (hit : Window 0x1605000 4096 p) : PrePostByte p := by
  unfold PrePostByte DmaRun.BarStore DmaRun.ControlStore
  unfold Window at hit
  omega

namespace NoBuffers

variable {e : PlatformEnv} {sig : SignalSchedule} {x y : PlatformState}
  {k : Nat} {o : StepObs}

theorem idle (h : NoBuffers x) : Admin.Inactive x.nic.dev :=
  ⟨h.read,h.tail,h.txPending,h.pool,h.pending⟩

theorem raise (h : NoBuffers x) (s : Option AsyncSignal) : NoBuffers (raiseSignal s x) := by
  have dev := (raised_fields s x).1
  have mem := (raised_fields s x).2.2.2.2.1
  constructor
  · rw [dev,h.dma]
  · rw [dev,h.pool]
  · rw [dev,h.pending]
  · rw [dev,mem]; exact h.admin
  · rw [dev,mem]; exact h.aenq
  · rw [dev,h.read]
  · rw [dev,h.tail]
  · rw [dev,h.txPending]

theorem service (h : NoBuffers x) (e : PlatformEnv) (t : BusCpu)
    (events : Admin.CommandEvents (barEvents x.nic.cfg t.external.ram))
    (cpu : Frame ConfigBytes x.cpu.external t.external.ram) :
    let y := (complete e x t).1
    NoBuffers y ∧ (x.nic.dev.ctrl.rxBacklog = [] → y.nic.dev.ctrl.rxBacklog = []) ∧
      Frame PrePostByte t.external.ram y.cpu.external := by
  let input := e.nicInput x.stepNum
  let io := applyBar0Writes x.nic.cfg x.nic.dev t.external.ram input
  let rx := deliverAsyncRx x.nic.cfg io.nic io.ram (e.rxFrames x.stepNum) input
  have after : Admin.BeforeIo x.nic.dev io := h.idle.io events input
  have same : rx = beginStep x.nic.cfg io.nic io.ram :=
    rx_empty_async after.idle.pool _ _ _ _
  have finished : Admin.Inactive rx.nic := by rw [same]; exact after.idle
  have cfg : Frame ConfigBytes x.cpu.external rx.ram :=
    cpu.trans (EgressRun.service_config x.nic.dev input (e.rxFrames x.stepNum) events.noReset)
  refine ⟨⟨h.dma,finished.pool,finished.receive,h.admin.keep cfg,h.aenq.keep cfg,
    finished.read,finished.tail,finished.pending⟩,?_,?_⟩
  · change x.nic.dev.ctrl.rxBacklog = [] → rx.nic.ctrl.rxBacklog = []
    rw [same]
    exact after.backlog
  · change Frame PrePostByte t.external.ram rx.ram
    rw [same]
    have writes := h.idle.writes events input h.dma (h.admin.keep cpu) (h.aenq.keep cpu)
    exact writes.frame fun _ hit miss => miss hit

theorem completeQuiet (h : NoBuffers x) (e : PlatformEnv) (t : BusCpu)
    (quiet : barEvents x.nic.cfg t.external.ram = [])
    (bar : Frame x.nic.cfg.bar0Range.contains x.cpu.external t.external.ram) :
    let y := (complete e x t).1
    NoBuffers y ∧ Frame (Window 0x1605000 4096) t.external.ram y.cpu.external := by
  obtain ⟨post,_,frame⟩ := h.service e t (.quiet quiet) (bar.mono fun _ hp => hp.bar x.nic.cfg)
  exact ⟨post,frame.mono fun _ hp => PrePostByte.rx hp⟩

theorem edge (h : NoBuffers x) (step : Edge e sig k x y o)
    (guard : CommandEdge e sig k x y o) :
    NoBuffers y ∧ (x.nic.dev.ctrl.rxBacklog = [] → y.nic.dev.ctrl.rxBacklog = []) ∧
      ∀ t, BusStep e (raiseSignal (sig k) x) t → Frame PrePostByte t.external.ram y.cpu.external := by
  obtain ⟨t,bus,rfl,rfl⟩ := retired_iff.mp step
  have cpu := guard.registers.cpu bus.ram
  have same := raised_fields (sig k) x
  rw [← same.2.2.2.2.1] at cpu
  obtain ⟨post,back,fr⟩ := (h.raise (sig k)).service e t guard.events cpu
  rw [same.1] at back
  refine ⟨post,back,?_⟩
  intro u issue
  rw [Option.some.inj (issue.ram.symm.trans bus.ram)]
  exact fr

end NoBuffers

end Kernel.Proofs.Direct.NicExec
