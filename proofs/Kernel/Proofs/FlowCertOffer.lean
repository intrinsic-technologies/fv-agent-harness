import Kernel.Proofs.FlowCertDoorbell
import Kernel.Proofs.NicExecDevice

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.FlowCert
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open NicAdmin
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {b c : PlatformState} {e : PlatformEnv} {o : StepObs}
  {sig : SignalSchedule} {i j : Nat} {cfg : Ena.Config} {m : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m}

structure Offered (w : InitialWorld) (b : PlatformState) : Prop where
  precise : Service.Precise w b
  dma : b.nic.cfg.dma = c6iMetalLayout.nicDma
  mac : b.nic.cfg.mac = w.deviceMac
  active : b.nic.dev.resetting = false
  free : b.nic.dev.ctrl.adminTail = none
  command : AwaitAttributes (armAdmin b.nic.dev 2)
  regs : NicBar.AdminRegs b.nic.cfg b.cpu.external
  bytes : AqBytes b.cpu.external 1 (wire 1 attributeBytesArray)

omit [Kernel.Proofs.NetworkConfig] in
theorem beforeControl (wait : AwaitAttributes (armAdmin s.nic 2))
    (free : s.nic.ctrl.adminTail = none) (i : Ena.Input) : serviceControl s i = s := by
  exact Early.idle_control (s := s) wait.before free i

omit [Kernel.Proofs.NetworkConfig] in
theorem earlyIdleService (d : Ena.Device) (m : Ram) (i : Ena.Input) (f : Option ByteArray)
    (early : Early d) (pending : d.ctrl.pendingRx = none) (free : d.ctrl.adminTail = none)
    (ready : Service.Shadow.Ready cfg d m) :
    let io := applyBar0Writes cfg d m i
    let out := deliverAsyncRx cfg io.nic io.ram f i
    out.nic = d ∧ out.ram = m := by
  let s := beginStep cfg d m
  have ctrl : serviceControl s i = s := Early.idle_control early free i
  have finish : finishRx s i = s := by
    simp only [finishRx,show s.nic.ctrl.pendingRx = none from pending]
  have prep : prepareService cfg d m i [] = s := by
    unfold s at ctrl finish ⊢
    simp only [prepareService,List.foldl_nil,ctrl,finish,List.foldl_cons,
      ready.fixed.ver,ready.fixed.ctrlVer,ready.fixed.caps,ready.fixed.devSts,ready.current,
      ↓reduceIte]
  have tx : serviceTx s i = s := by
    simp only [serviceTx,show s.nic.ctrl.txTail = none from early.tail,completeTx,
      show s.nic.ctrl.txPending = [] from early.pending]
  have io : applyBar0Writes cfg d m i = s := by
    simp only [applyBar0Writes,ready.events,prep,tx]
    rfl
  dsimp only
  rw [io]
  have recv := rx_empty_async (d := d) early.pool cfg m f i
  exact ⟨congrArg Kernel.Proofs.Checked.Ena.Step.nic recv,congrArg Kernel.Proofs.Checked.Ena.Step.ram recv⟩

theorem Offered.dev (h : Offered w b) (q : NicExec.Quiet w e sig i b c o)
    (edge : Edge e sig i b c o) : c.nic.dev = b.nic.dev := by
  obtain ⟨ram,ret,_⟩ := q.retired
  have none := q.tracked.quiet.2.2
  have outcome := after_control edge ret (by simp [none])
  dsimp only at outcome
  rw [none,List.foldl_nil,(raised_fields (sig i) b).1] at outcome
  rw [beforeControl (s := beginStep b.nic.cfg b.nic.dev ram) h.command h.free] at outcome
  have a := h.command.early
  have quiet : NoTraffic b.nic.dev := ⟨a.tx,a.rx,a.pool,a.tail,a.pending,h.command.idle⟩
  exact (outcome quiet).1

theorem Offered.step (h : Offered w b) (q : NicExec.Quiet w e sig i b c o)
    (edge : Edge e sig i b c o) : Offered w c := by
  have eq := q.tracked.cfg
  have dev := h.dev q edge
  obtain ⟨t,_,ret,_,fr⟩ := q.completion edge
  have current := h.precise.ready.frame (fr.mono fun p hp =>
    .inr (Service.poll_bar b.nic.cfg p hp))
  have ram : c.cpu.external = t.external.ram := by
    rw [ret]
    let x := raiseSignal (sig i) b
    have lift : x.nic = b.nic := (raised_fields (sig i) b).1
    have early : Early x.nic.dev := by rw [lift]; exact h.command.before
    have empty : x.nic.dev.ctrl.pendingRx = none := by rw [lift]; exact h.command.idle
    have free : x.nic.dev.ctrl.adminTail = none := by rw [lift]; exact h.free
    have ready : Service.Shadow.Ready x.nic.cfg x.nic.dev t.external.ram := by
      rw [lift]
      exact current
    exact (earlyIdleService x.nic.dev t.external.ram (e.nicInput x.stepNum)
      (e.rxFrames x.stepNum) early empty free ready).2
  refine ⟨q.tracked.precise,by rw [eq,h.dma],by rw [eq,h.mac],by rw [dev,h.active],
    by rw [dev,h.free],by rw [dev]; exact h.command,?_,?_⟩
  · rw [eq,ram]
    exact h.regs.keep (fr.mono fun _ hp => .inr (hp.bar b.nic.cfg))
  · rw [ram]
    apply h.bytes.frame (by decide)
    apply fr.mono
    intro p hp
    left
    rw [h.dma]
    change 0x1601000 ≤ p.toNat ∧ p.toNat < 0x1601800 at hp
    change 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000
    omega

end Kernel.Proofs.Direct.FlowCert
