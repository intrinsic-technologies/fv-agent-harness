import Kernel.Proofs.FlowCertTransportEarlyQueue
import Kernel.Proofs.RunGuardHostArmed

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry FlowCert NicAdmin.Submit NicBar RunGuardCold
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {model b c x y : PlatformState} {i j h u : Nat} {s a ret : Addr} {cmd : ByteArray}

theorem signalRingKept (he : EnvValid c6iMetalLayout e) (q : Call w e s a ret h cmd b)
    (idle : AdminIdle b.nic.dev) (active : b.nic.dev.resetting = false)
    (regs : AdminRegs b.nic.cfg b.cpu.external) (events : AenqRegs b.nic.cfg b.cpu.external)
    (ring : InitialRing b) (head : b.nic.dev.adminHead = h)
    (bytes : NicAdmin.wire h cmd = NicAdmin.earlyWire h) :
    Resume.PlanCost e sig (Kept (NicAdmin.ReadCheck w e sig)) 116 i b
      (fun j y => Signalled w e sig s a ret h cmd i b j y ∧ InitialRing y) := by
  have state := idleEvents idle q.ready.dma ring events
  apply (aqSignal (i := i) (sig := sig) q he (.early q.ready.dma idle regs events) state).weaken
  rintro j y ⟨sent,l,c,d,path,_,_,run,_,endBell⟩
  have same := (idle.preAq (path.map fun _ _ _ _ _ step => step.1)).1
  obtain ⟨k,x,o,_,fired⟩ := endBell.last
  exact ⟨sent,firedRing fired run.state (same.symm ▸ idle)
    (by rw [same,active]) (run.admin regs) (by rw [same,head]) bytes⟩

theorem launchFirstRingKept (hb : Booted pin w e model) (out : HostEntry w e c b)
    (ready : NicBar.Ready w e b) (tail : memLoad b.cpu.external 0x62a9e0 16 = 0)
    (cur : RunMac.Cursor w e sig model i b) (pc : PC.Before (traceWith e sig model) i)
    (regs : AdminRegs b.nic.cfg b.cpu.external) (events : AenqRegs b.nic.cfg b.cpu.external)
    (pages : initialized 7 b.cpu.external) :
    Resume.PlanCost e sig (Kept (NicAdmin.ReadCheck w e sig)) 116 i b
      (fun j y => FirstPoll w e sig model i b j y ∧ InitialRing y) := by
  have mac : b.nic.cfg.mac = w.deviceMac := by
    rw [← cur.state,RunIngress.trace_cfg]
    exact (entry hb).mac
  have hist := NicAdmin.History.init cur.covers cur.state ready.dma mac out.ready.dev
  have idle : AdminIdle b.nic.dev := out.ready.dev.symm ▸ AdminIdle.reset
  have q := hostCall out ready tail
  have active : b.nic.dev.resetting = false := by rw [out.ready.dev]; rfl
  apply (signalRingKept (i := i) (sig := sig) hb.2.1 q idle active regs events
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

theorem launchSecondRingKept (he : EnvValid c6iMetalLayout e)
    (q : Call w e s a ret 1 attributeBytesArray b)
    (idle : AdminIdle b.nic.dev) (active : b.nic.dev.resetting = false)
    (req : AwaitAttributes (armAdmin b.nic.dev 2))
    (cur : RunMac.Cursor w e sig model i b) (hist : NicAdmin.History w e sig model i b)
    (pc : PC.Before (traceWith e sig model) i) (regs : AdminRegs b.nic.cfg b.cpu.external)
    (events : AenqRegs b.nic.cfg b.cpu.external)
    (marks : ClearFrom 1 b.cpu.external) (ring : InitialRing b)
    (enabled : b.nic.dev.ctrl.disabled = false) :
    Resume.PlanCost e sig (Kept (NicAdmin.ReadCheck w e sig)) 116 i b
      (fun j y => SecondPoll w e sig model s a ret i b j y ∧
        InitialRing y ∧ y.nic.dev.ctrl.disabled = false) := by
  apply (signalRingKept (i := i) (sig := sig) he q idle active regs events ring
    req.head rfl).weaken
  rintro j y ⟨sent,after⟩
  obtain ⟨launched,armed⟩ := sent.early q idle cur hist pc regs events req.head req.ok marks rfl
  exact ⟨⟨launched,armed,sent,launched.attributes idle active req⟩,after,
    secondEnabled launched idle active req enabled⟩

theorem armedHostKept (h : ResetAt w e sig b i x) (hb : Booted pin w e b)
    (start : NicExec.AdminStart w e sig u c i x) :
    Resume.PlanCost e sig (Kept (NicAdmin.ReadCheck w e sig)) 337 i x
      (HostArmed w e sig b i x) := by
  refine (atHostKept h.post hb start.pc).bind (m := 116) ?_
  intro k y host
  obtain ⟨_,_,_,entry,_,_⟩ := host.call.history
  have plan := launchFirstRingKept hb entry host.call.ready host.count host.call.cursor
    host.prior host.call.admin host.call.events host.call.zero
  apply (pcHistory plan).weaken
  rintro j z ⟨steps,late,first,ring⟩
  obtain ⟨p,l,c,t,ret,lo,hi,pre⟩ := host.state
  have frame := submitFrame first.toHostStarted
  have report := pre.report.read (steps.map fun _ _ _ _ _ step => step.1) first.ready frame
  obtain ⟨_,prior,clear⟩ := host.before hb
  obtain ⟨next,kept⟩ := first.signal.beforePost (by decide) prior
  refine ⟨?_,⟨k,y,host,late,steps,first⟩,next,clear.frame kept,ring⟩
  exact ⟨h,host.path.trans steps,host.call.strings.trans first.strings,
    (host.tables hb).trans (frame.mono fun _ => Gdt.fixed hb.1),
    (PortCodec.hostFrame host.call).trans frame,host.ramfs.nic hb.1 frame,host.files.nic hb.1 frame,
    ⟨p,l,c,t,ret,lo,hi,report⟩,k,y,host,late,first.toHostStarted⟩

end Kernel.Proofs.Direct.NetRun.Early
