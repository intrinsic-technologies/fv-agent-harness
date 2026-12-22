import Kernel.Proofs.DmaRunOnline

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

def Hardware (d : Ena.Device) : Prop :=
  ∃ tx rx, d.tx = some tx ∧ d.rx = some rx ∧
    tx.sqBase.isSome ∧ rx.sqBase.isSome ∧ rx.posted = 32 ∧
    d.adminHead = 11 ∧ d.ctrl.rss = true ∧
    d.ctrl.disabled = true ∧ d.ctrl.groups = 0 ∧
    ((d.ctrl.credits = d.ctrl.produced + 16 ∧ d.ctrl.link = true) ∨
     (d.ctrl.produced + d.ctrl.pendingEvents.length ≤ d.ctrl.credits ∧
      d.ctrl.credits < d.ctrl.produced + 16)) ∧
    d.ctrl.failed = false

theorem online_iff (a : PlatformState) :
    Online a ↔ ramReadU32 a.cpu.external KernelLinkMap.pinned.nicOnlineFlag = 1 ∧
      Hardware a.nic.dev := Iff.rfl

theorem hardware_of_event {a b : Ena.Device} {i : Ena.Input} {ws : List DmaWrite}
    (before : Hardware a) (tick : EventStep a b i ws)
    (queues : ∃ z, (z = a ∨ ∃ up, z = drained a up) ∧ RxFrame z b)
    (paid : EventBudget a) :
    Hardware b := by
  obtain ⟨tx,rx,ht,hr,ts,rs,posts,head,rss,disabled,groups,credits,failed⟩ := before
  have fields :
      b.tx = some tx ∧ b.adminHead = 11 ∧ b.ctrl.rss = true ∧ b.ctrl.disabled = true ∧
      b.ctrl.groups = 0 ∧ b.ctrl.failed = false ∧ ∃ j, b.rx = some {rx with head := j} := by
    obtain ⟨z,kind,frame⟩ := queues
    rcases kind with rfl | ⟨up,rfl⟩
    all_goals
      exact ⟨(congrArg Ena.Device.tx frame.same).trans ht,
        (congrArg Ena.Device.adminHead frame.same).trans head,
        (congrArg (fun d => d.ctrl.rss) frame.same).trans rss,
        (congrArg (fun d => d.ctrl.disabled) frame.same).trans disabled,
        (congrArg (fun d => d.ctrl.groups) frame.same).trans groups,
        (congrArg (fun d => d.ctrl.failed) frame.same).trans failed,frame.queue rx hr⟩
  obtain ⟨tx',head',rss',disabled',groups',failed',j,rx'⟩ := fields
  refine ⟨tx,{rx with head := j},tx',rx',ts,rs,posts,head',rss',disabled',groups',?_,failed'⟩
  exact tick.online paid credits

theorem hardware_step (e : PlatformEnv) {a : PlatformState} {t : BusCpu}
    (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma)
    (onl : Hardware a.nic.dev) (idle : BootIdle a.nic.dev)
    (quiet : barEvents a.nic.cfg a.cpu.external = [])
    (bar : Frame a.nic.cfg.bar0Range.contains a.cpu.external t.external.ram)
    (paid : EventBudget a.nic.dev) (regs : NicBar.AenqRegs a.nic.cfg a.cpu.external) :
    let out := complete e a t
    Hardware out.1.nic.dev ∧ BootIdle out.1.nic.dev ∧
      EventStep a.nic.dev out.1.nic.dev (e.nicInput a.stepNum) out.2.deviceJournal := by
  have groups : a.nic.dev.ctrl.groups = 0 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,h,_⟩ := onl
    exact h
  let io := applyBar0Writes a.nic.cfg a.nic.dev t.external.ram (e.nicInput a.stepNum)
  obtain ⟨ok,event,z,kind,keep⟩ := boot_io a.nic.cfg a.nic.dev t.external.ram
    (e.nicInput a.stepNum) dma (Service.Shadow.events_frame quiet (bar.mono fun _ h => h.1))
    groups idle (regs.beforeService bar)
  have log := async_logs a.nic.cfg io.nic io.ram (e.rxFrames a.stepNum)
    (e.nicInput a.stepNum) io.journal
  have rx := async_frame a.nic.cfg io.nic io.ram (e.rxFrames a.stepNum) (e.nicInput a.stepNum)
  have tick := event.frame rx log.event
  exact ⟨hardware_of_event onl tick ⟨z,kind,keep.trans rx⟩ paid,ok.frame rx,tick⟩

end Kernel.Proofs.Direct.DmaRun
