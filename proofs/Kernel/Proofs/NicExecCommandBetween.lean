import Kernel.Proofs.NicExecCommandWatch
import Kernel.Proofs.FlowCertAdminHandle

namespace Kernel.Proofs.Direct.NicExec.Admin
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.Guarantees
open NicAdmin FlowCert NicBar
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {cfg : Ena.Config} {m n : Ram} {s a t : Kernel.Proofs.Checked.Ena.Step cfg m} {d z : Ena.Device}
  {e : PlatformEnv} {sig : SignalSchedule} {x y : PlatformState} {o : StepObs} {h k : Nat}

variable {j : Nat} {P : Check}

structure Between (h : Nat) (d : Ena.Device) : Prop where
  quiet : Inactive d
  idle : d.ctrl.adminTail = none
  head : d.adminHead = h
  clean : d.ctrl.failed = false
  layout : LayoutAt h d

theorem Between.start (idle : DmaRun.BootIdle d) (pool : d.ctrl.rxPool = [])
    (empty : d.ctrl.pendingRx = none) (head : d.adminHead = h)
    (clean : d.ctrl.failed = false) (layout : LayoutAt h d) : Between h d :=
  ⟨⟨idle.read,idle.tail,idle.pending,pool,empty⟩,idle.admin,head,clean,layout⟩

theorem Between.events (p : Between h d) (z : Ena.Device) : Between h (Admin.events d z) :=
  ⟨⟨p.quiet.read,p.quiet.tail,p.quiet.pending,p.quiet.pool,p.quiet.receive⟩,p.idle,p.head,p.clean,
    ⟨p.layout.ready,p.layout.live,p.layout.enabled,p.layout.tx,p.layout.rx,p.layout.groups,p.layout.rss,
      p.layout.host,p.layout.openAQ,p.layout.extra,p.layout.fresh,p.layout.configured,p.layout.latch,
      p.layout.intact⟩⟩

theorem Between.credit (p : Between h d) (n : Nat) :
    Between h {d with ctrl := {d.ctrl with credits := n}} :=
  ⟨⟨p.quiet.read,p.quiet.tail,p.quiet.pending,p.quiet.pool,p.quiet.receive⟩,p.idle,p.head,p.clean,
    ⟨p.layout.ready,p.layout.live,p.layout.enabled,p.layout.tx,p.layout.rx,p.layout.groups,p.layout.rss,
      p.layout.host,p.layout.openAQ,p.layout.extra,p.layout.fresh,p.layout.configured,p.layout.latch,
      p.layout.intact⟩⟩

theorem Between.offer (p : Between h s.nic) (i : Ena.Input) :
    Between h (offerEvent s i).nic := by
  have update : (offerEvent s i).nic = Admin.events s.nic (offerEvent s i).nic := by
    dsimp only [offerEvent]
    split
    · split
      · split <;> rfl
      · rfl
    · rfl
  rw [update]
  exact p.events _

theorem Between.send (p : Between h s.nic) (i : Ena.Input) (_dma : cfg.dma = c6iMetalLayout.nicDma) :
    Between h (sendEvent s i).nic := by
  have update : (sendEvent s i).nic = Admin.events s.nic (sendEvent s i).nic := by
    dsimp only [sendEvent]
    split
    · split
      · simp only [Admin.events,withCtrl,RunService.field_nic,RunService.bytes_nic]
      · rfl
    · rfl
  rw [update]
  exact p.events _

theorem Between.step (edge : Edge e sig k x y o)
    (retired : retiredMemory e (raiseSignal (sig k) x) = some m)
    (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma) (s : Kernel.Proofs.Checked.Ena.Step x.nic.cfg m)
    (handled : o.mmioWrites.foldl handle (beginStep x.nic.cfg x.nic.dev m) = s)
    (p : Between h s.nic) : Between h y.nic.dev := by
  let i := e.nicInput (raiseSignal (sig k) x).stepNum
  have idle : NicBar.adminPhase s i = s := by simp only [NicBar.adminPhase,p.idle]
  have after : Between h (eventSuffix (NicBar.adminPhase s i) i).nic := by
    rw [idle]
    exact Between.send (s := offerEvent s i) (p.offer i) i dma
  have eq := (controlExact edge retired dma s handled p.quiet.read after.quiet).2
  rw [eq]
  exact after

theorem Between.through (p : Between h x.nic.dev) (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma)
    (path : Span e sig P k x j y)
    (noio : ∀ {l a c obs}, P l a c obs → obs.mmioWrites = []) :
    Between h y.nic.dev := by
  suffices y.nic.cfg.dma = c6iMetalLayout.nicDma ∧ Between h y.nic.dev from this.2
  refine path.fold (fun _ z => z.nic.cfg.dma = c6iMetalLayout.nicDma ∧ Between h z.nic.dev)
    ⟨dma,p⟩ ?_
  rintro l a c obs ⟨base,pre⟩ edge check
  obtain ⟨cpu,bus,_⟩ := retired_iff.mp edge
  exact ⟨by rw [edge.timing.2.2.1,base],
    Between.step edge bus.ram base (beginStep a.nic.cfg a.nic.dev cpu.external.ram)
      (by rw [noio check,List.foldl_nil]) pre⟩

theorem handleDoor (s : Kernel.Proofs.Checked.Ena.Step cfg m) (v : UInt32)
    (active : s.nic.resetting = false) (idle : s.nic.ctrl.adminTail = none) :
    let t := handle s ⟨Reg.aqDb,v⟩
    Frame ControlMem s.ram t.ram ∧ Dma.aenqWrites t.journal = Dma.aenqWrites s.journal := by
  let a := setReg s Reg.aqDb sentinel.toNat
  have same : a.nic = s.nic :=
    (Service.Shadow.write s (off := Reg.aqDb) (by decide) sentinel.toNat).1
  have cap : handle s ⟨Reg.aqDb,v⟩ = if !s.nic.ctrl.wedged then
      withCtrl a {s.nic.ctrl with adminTail := some v.toNat} else a := by
    change (if a.nic.resetting then a else
      if !a.nic.ctrl.wedged && a.nic.ctrl.adminTail.isNone then
        withCtrl a {a.nic.ctrl with adminTail := some v.toNat}
      else a) = _
    rw [same,active,idle]
    simp
  dsimp only
  rw [cap]
  split <;> exact ⟨control_write s sentinel.toNat (off := Reg.aqDb) (by unfold OtherWord; decide),
    ack_log s (off := Reg.aqDb) (by decide) sentinel.toNat⟩

theorem Between.armed (pre : Between h d) (m : Ram) :
    Tracking h (armAdmin d (h+1)) m :=
  ⟨⟨pre.quiet.read,pre.quiet.tail,pre.quiet.pending,pre.quiet.pool,pre.quiet.receive⟩,
    .inl ⟨pre.head,pre.clean,rfl,⟨pre.layout.ready,pre.layout.live,pre.layout.enabled,
      pre.layout.tx,pre.layout.rx,pre.layout.groups,pre.layout.rss,pre.layout.host,
      pre.layout.openAQ,pre.layout.extra,pre.layout.fresh,pre.layout.configured,
      pre.layout.latch,pre.layout.intact⟩⟩⟩

theorem Between.door (pre : Between h x.nic.dev) (state : EventState 0 false x)
    (lo : 2 ≤ h) (hi : h < 10) (credit : h = 4 → x.nic.dev.ctrl.credits = 16)
    (edge : Edge e sig k x y o) (ret : retiredMemory e (raiseSignal (sig k) x) = some m)
    (event : o.mmioWrites = [⟨Reg.aqDb,(h+1).toUInt32⟩])
    (cpu : Frame ControlMem x.cpu.external m) (regs : AdminRegs x.nic.cfg m)
    (wireBytes : AqBytes m h (wire h (request h))) (zero : h = 9 → RssZero m) :
    Tracking h y.nic.dev y.cpu.external ∧ EventRing y.nic.dev y.cpu.external 0 false ∧
      y.nic.dev.ctrl.credits = x.nic.dev.ctrl.credits ∧ EventTrace x y o := by
  let a := beginStep x.nic.cfg x.nic.dev m
  let v := (h+1).toUInt32
  let t := handle a ⟨Reg.aqDb,v⟩
  have handled : o.mmioWrites.foldl handle a = t := by rw [event]; rfl
  obtain ⟨eq,admin⟩ := adminHandle a v pre.layout.live pre.idle regs pre.layout.openAQ
  have dev : t.nic = armAdmin x.nic.dev (h+1) := by
    have val : v.toNat = h+1 := Nat.mod_eq_of_lt (by omega : h+1 < 4294967296)
    exact eq.trans (congrArg (armAdmin x.nic.dev) val)
  obtain ⟨frame,log⟩ := handleDoor a v pre.layout.live pre.idle
  have held : Frame ControlMem x.cpu.external t.ram := cpu.trans frame
  have page : Frame EventPage x.cpu.external t.ram := held.mono fun _ hp => .inr (.inr hp)
  have aenq := state.aenq.keep (held.mono fun _ hp => .inl hp)
  have ring : EventRing t.nic t.ram 0 false := by
    rw [dev]
    exact state.ring.carry rfl rfl state.ring.reserved state.ring.room state.ring.pending page
  have inputs : Frame AdminInput m t.ram := by
    have writes := (DmaRun.WritesIn.refl a).reg sentinel.toNat (off := Reg.aqDb) (by decide)
    unfold t
    rw [adminCapture a v pre.layout.live pre.idle pre.layout.openAQ]
    refine writes.frame ?_
    intro p hit hp
    unfold DmaRun.BarStore at hit
    unfold AdminInput Window at hp
    omega
  have bytes := wireBytes.frame (by omega) (inputs.mono fun _ hp => .inl hp)
  have credits : t.nic.ctrl.credits = x.nic.dev.ctrl.credits := by rw [dev]; rfl
  obtain ⟨out,post,same,ev⟩ := tick edge ret state.dma t handled ring
    (by rw [dev]; rfl) (by rw [dev]; rfl) page log admin aenq lo hi
    (by rw [dev]; exact pre.armed _) (fun eq => credits.trans (credit eq)) bytes
    (fun eq => rssKeep (zero eq) inputs)
  exact ⟨out,post,same.trans credits,ev⟩

end Kernel.Proofs.Direct.NicExec.Admin
