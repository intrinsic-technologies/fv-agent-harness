import Kernel.Proofs.RunGuardAdminEvents

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Registry FlowCert NicAdmin.Submit NicBar

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {model b c x y : PlatformState} {i j h : Nat} {s a ret : Addr} {cmd : ByteArray}

abbrev InitialRing (x : PlatformState) : Prop := EventRing x.nic.dev x.cpu.external 0 false

omit [Kernel.Proofs.NetworkConfig] in
theorem resetRing (reset : b.nic.dev = {resetFinished := true})
    (pages : initialized 7 b.cpu.external) : InitialRing b := by
  apply EventRing.initial (by rw [reset]) (by rw [reset]; decide)
    (by rw [reset]) (by rw [reset])
  intro p _
  have hit := (eventAddr.slot p 4 (by decide)).page
  apply pages
  unfold EventPage Window at hit
  unfold Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem idleEvents (idle : AdminIdle x.nic.dev) (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma)
    (ring : InitialRing x) (events : AenqRegs x.nic.cfg x.cpu.external) : EventState 0 false x :=
  ⟨dma,⟨idle.early.read,idle.free,idle.early.tail,idle.early.pending⟩,ring,events,
    .empty idle.early.pool idle.early.rx⟩

theorem signalRing (he : EnvValid c6iMetalLayout e) (q : Call w e s a ret h cmd b)
    (idle : AdminIdle b.nic.dev) (active : b.nic.dev.resetting = false)
    (regs : AdminRegs b.nic.cfg b.cpu.external) (events : AenqRegs b.nic.cfg b.cpu.external)
    (ring : InitialRing b) (head : b.nic.dev.adminHead = h)
    (bytes : NicAdmin.wire h cmd = NicAdmin.earlyWire h) :
    Resume.PlanCost e sig (PC.protect (NicAdmin.ReadCheck w e sig)) 116 i b
      (fun j y => Signalled w e sig s a ret h cmd i b j y ∧ InitialRing y) := by
  have state := idleEvents idle q.ready.dma ring events
  apply (q.signalEvents (i := i) (sig := sig) he (.early q.ready.dma idle regs events) state).weaken
  rintro j y ⟨sent,l,c,d,path,_,_,run,_,endBell⟩
  have same := (idle.preAq (path.map fun _ _ _ _ _ step => step.1)).1
  obtain ⟨k,x,o,_,fired⟩ := endBell.last
  exact ⟨sent,firedRing fired run.state (same.symm ▸ idle)
    (by rw [same,active]) (run.admin regs) (by rw [same,head]) bytes⟩

theorem launchFirstRing (hb : Booted pin w e model) (out : HostEntry w e c b)
    (ready : NicBar.Ready w e b) (tail : memLoad b.cpu.external 0x62a9e0 16 = 0)
    (cur : RunMac.Cursor w e sig model i b) (pc : PC.Before (traceWith e sig model) i)
    (regs : AdminRegs b.nic.cfg b.cpu.external) (events : AenqRegs b.nic.cfg b.cpu.external)
    (pages : initialized 7 b.cpu.external) :
    Resume.PlanCost e sig (PC.protect (NicAdmin.ReadCheck w e sig)) 116 i b
      (fun j y => FirstPoll w e sig model i b j y ∧ InitialRing y) := by
  have mac : b.nic.cfg.mac = w.deviceMac := by
    rw [← cur.state,RunIngress.trace_cfg]
    exact (entry hb).mac
  have hist := NicAdmin.History.init cur.covers cur.state ready.dma mac out.ready.dev
  have idle : AdminIdle b.nic.dev := out.ready.dev.symm ▸ AdminIdle.reset
  have q := hostCall out ready tail
  have active : b.nic.dev.resetting = false := by rw [out.ready.dev]; rfl
  apply (signalRing (i := i) (sig := sig) hb.2.1 q idle active regs events
    (resetRing out.ready.dev pages) (by rw [out.ready.dev]; rfl) rfl).weaken
  rintro j y ⟨sent,ring⟩
  obtain ⟨launched,armed⟩ := sent.early q idle cur hist pc regs events
    (by rw [out.ready.dev]; rfl) (by rw [out.ready.dev]; rfl) (.initial pages) rfl
  obtain ⟨_,_,_,bell,dev,ar,ev,next,endBell⟩ := launched.sent
  obtain ⟨k,x,o,eq,fired⟩ := endBell.last
  have data := out.host.frame (bell.data.mono fun _ hp => .inl hp)
  obtain ⟨post,_,rearmed⟩ := fired.host (dev.trans out.ready.dev) ar ev data
  refine ⟨⟨⟨launched,out.host.frame (launched.data.mono fun _ hp => .inl hp),rearmed,k,eq,?_⟩,
    armed,sent⟩,ring⟩
  rw [(fired.pauses.traced next.state next.covers).2.1]
  exact post

omit [Kernel.Proofs.NetworkConfig] in
theorem attributesEnabled (d : Ena.Device) (input : Ena.Input)
    (enabled : d.ctrl.disabled = false) : (afterAttributes d input).ctrl.disabled = false := by
  unfold afterAttributes completedDevice
  repeat' split
  all_goals exact enabled

theorem secondEnabled (out : Launched w e sig model s a ret 1 attributeBytesArray i b j y)
    (idle : AdminIdle b.nic.dev) (active : b.nic.dev.resetting = false)
    (req : AwaitAttributes (armAdmin b.nic.dev 2)) (enabled : b.nic.dev.ctrl.disabled = false) :
    y.nic.dev.ctrl.disabled = false := by
  obtain ⟨_,_,d,_,same,ar,_,_,sent⟩ := out.sent
  obtain ⟨_,_,_,_,f⟩ := sent.last
  have mac : d.nic.cfg.mac = w.deviceMac := by
    rw [← f.cfg,← f.issued.edge.timing.2.2.1,out.hist.mac]
  have effect := f.attributes ar mac (same.symm ▸ idle) (by rw [same,active])
    (by rw [same]; exact req)
  rw [effect.1,same]
  exact attributesEnabled _ _ enabled

theorem launchSecondRing (he : EnvValid c6iMetalLayout e)
    (q : Call w e s a ret 1 attributeBytesArray b)
    (idle : AdminIdle b.nic.dev) (active : b.nic.dev.resetting = false)
    (req : AwaitAttributes (armAdmin b.nic.dev 2))
    (cur : RunMac.Cursor w e sig model i b) (hist : NicAdmin.History w e sig model i b)
    (pc : PC.Before (traceWith e sig model) i) (regs : AdminRegs b.nic.cfg b.cpu.external)
    (events : AenqRegs b.nic.cfg b.cpu.external)
    (marks : ClearFrom 1 b.cpu.external) (ring : InitialRing b)
    (enabled : b.nic.dev.ctrl.disabled = false) :
    Resume.PlanCost e sig (PC.protect (NicAdmin.ReadCheck w e sig)) 116 i b
      (fun j y => SecondPoll w e sig model s a ret i b j y ∧
        InitialRing y ∧ y.nic.dev.ctrl.disabled = false) := by
  apply (signalRing (i := i) (sig := sig) he q idle active regs events ring
    req.head rfl).weaken
  rintro j y ⟨sent,after⟩
  obtain ⟨launched,armed⟩ := sent.early q idle cur hist pc regs events req.head req.ok marks rfl
  exact ⟨⟨launched,armed,sent,launched.attributes idle active req⟩,after,
    secondEnabled launched idle active req enabled⟩

end Kernel.Proofs.Direct.RunGuardCold
