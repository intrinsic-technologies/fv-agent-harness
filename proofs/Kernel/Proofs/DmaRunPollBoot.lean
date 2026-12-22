import Kernel.Proofs.NicExecCommandBetween
import Kernel.Proofs.DmaRunPollEarly

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open NicExec.Admin (Between Inactive Tracking Watching request rssKeep inactive_device)
open NicAdmin (AqBytes wire)
open NicBar (AdminRegs AenqRegs ConfigBytes readPhase adminPhase)
open FlowCert (RssZero AdminInput)
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

variable {cfg : Ena.Config} {m n : Ram} {d : Ena.Device} {s : Kernel.Proofs.Checked.Ena.Step cfg m}
  {h : Nat} {x : PlatformState}

structure BootPoll (cfg : Ena.Config) (d : Ena.Device) (m : Ram) : Prop where
  admin : AdminRegs cfg m
  aenq : AenqRegs cfg m
  idle : Inactive d
  tx : TxGeometry d
  rx : RxPost.Programmed d
  pending : d.ctrl.adminTail ≠ none → ∃ h, 2 ≤ h ∧ h < 10 ∧ NicExec.Admin.Pending h d ∧
    (h = 4 → d.ctrl.credits = 16) ∧ AqBytes m h (wire h (request h)) ∧ (h = 9 → RssZero m)

theorem BootPoll.ofBetween (pre : Between h d) (admin : AdminRegs cfg m) (aenq : AenqRegs cfg m) :
    BootPoll cfg d m :=
  ⟨admin,aenq,pre.quiet,pre.layout.txGeometry pre.quiet,pre.layout.programmed pre.quiet,
    fun live => (live pre.idle).elim⟩

theorem BootPoll.ofTracking (track : Tracking h d n) (lo : 2 ≤ h) (hi : h < 10)
    (admin : AdminRegs cfg m) (aenq : AenqRegs cfg m)
    (credit : h = 4 → d.ctrl.credits = 16) (bytes : AqBytes m h (wire h (request h)))
    (zero : h = 9 → RssZero m) : BootPoll cfg d m := by
  refine ⟨admin,aenq,track.inactive,track.txGeometry,track.programmed,?_⟩
  intro live
  rcases track.status with q | q
  · exact ⟨h,lo,hi,q,credit,bytes,zero⟩
  · exact (live q.tail).elim

theorem BootPoll.ofWatching (watch : Watching h x) :
    BootPoll x.nic.cfg x.nic.dev x.cpu.external :=
  .ofTracking watch.state watch.lo watch.hi watch.admin watch.aenq watch.credit
    watch.requestBytes watch.zero

theorem BootPoll.single (p : BootPoll cfg d m) : SingleAdmin d := by
  intro tail hit
  obtain ⟨_,_,_,pending,_⟩ := p.pending (by simp [hit])
  rw [pending.head]
  exact Option.some.inj (hit.symm.trans pending.tail)

theorem BootPoll.frame (p : BootPoll cfg d m) (data : Frame AdminInput m n)
    (regs : Frame ConfigBytes m n) : BootPoll cfg d n := by
  refine ⟨p.admin.keep regs,p.aenq.keep regs,p.idle,p.tx,p.rx,?_⟩
  intro live
  obtain ⟨h,lo,hi,q,credit,bytes,zero⟩ := p.pending live
  exact ⟨h,lo,hi,q,credit,bytes.frame (by omega) (data.mono fun _ hp => .inl hp),
    fun eq => rssKeep (zero eq) data⟩

theorem BootPoll.control (p : BootPoll cfg s.nic s.ram) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (i : Ena.Input) : BootPoll cfg (serviceControl s i).nic s.ram := by
  have rd : readPhase s i = s := by simp only [readPhase,p.idle.read]
  rw [NicBar.control_split,rd,FlowCert.eventSuffix_nic]
  by_cases empty : s.nic.ctrl.adminTail = none
  · have same : adminPhase s i = s := by simp only [adminPhase,empty]
    rw [same]
    have a := p.idle
    exact ⟨p.admin,p.aenq,⟨a.read,a.tail,a.pending,a.pool,a.receive⟩,
      ⟨p.tx.queue,p.tx.saved⟩,⟨p.rx.wires,p.rx.queue⟩,fun live => (live empty).elim⟩
  obtain ⟨j,lo,hi,q,credit,bytes,zero⟩ := p.pending empty
  have track : Tracking j s.nic s.ram := ⟨p.idle,.inl q⟩
  obtain ⟨post,notice⟩ := track.phase i dma p.admin lo hi credit bytes zero
  exact .ofTracking (post.events (NicBar.eventSuffix (adminPhase s i) i).nic)
    lo hi p.admin p.aenq (fun eq => notice.credits.trans (credit eq)) bytes zero

private theorem bootAway (a : Addr) (store : ServiceStore a.toNat) : ¬ AdminInput a := by
  unfold ServiceStore PrepareStore BarStore ControlStore at store
  unfold AdminInput Window
  omega

theorem BootPoll.service (p : BootPoll cfg (captureStep cfg d m).nic (captureStep cfg d m).ram)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (i : Ena.Input) (f : Option ByteArray)
    (safe : ∀ u ∈ barEvents cfg m, u.offset ≠ Reg.devCtl) :
    let io := applyBar0Writes cfg d m i
    let out := deliverAsyncRx cfg io.nic io.ram f i
    ServiceTargets cfg d m i ∧ BootPoll cfg out.nic out.ram := by
  let io := applyBar0Writes cfg d m i
  let ctl := serviceControl (captureStep cfg d m) i
  let out := deliverAsyncRx cfg io.nic io.ram f i
  have control := ControlTargets.registered _ i p.idle.read p.admin p.aenq
  have after := p.control dma i
  have targets := ServiceTargets.ofControl dma control after.tx after.rx
  have same : io.nic = ctl.nic := inactive_device cfg d m i after.idle
  have pool : io.nic.ctrl.rxPool = [] := by rw [same]; exact after.idle.pool
  have finish : out.nic = ctl.nic := by
    unfold out
    rw [rx_empty_async pool]
    exact same
  have bar : Frame AdminInput m (captureStep cfg d m).ram :=
    (capture_writes cfg d m).frame fun a hit => bootAway a (.inl (.inl hit))
  have data : Frame AdminInput m out.ram := (service_away dma targets f bootAway).service
  refine ⟨targets,?_⟩
  change BootPoll cfg out.nic out.ram
  rw [finish]
  exact after.frame (fun a hit => (data a hit).trans (bar a hit).symm)
    (poll_frames dma i f safe targets).2

end Kernel.Proofs.Direct.DmaRun
