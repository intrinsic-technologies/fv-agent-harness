import Kernel.Proofs.DmaRunFinish
import Kernel.Proofs.NicBarConfigBytes
import Kernel.Spec.Guarantees.NicStatus

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {a b : PlatformState} {t : BusCpu} {e : PlatformEnv}
  {cfg : Ena.Config} {m n : Ram} {i : Ena.Input} {ws : List DmaWrite}

theorem online_flag (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma) (e : PlatformEnv) (t : BusCpu) :
    ramReadU32 (complete e a t).1.cpu.external KernelLinkMap.pinned.nicOnlineFlag =
      ramReadU32 t.external.ram KernelLinkMap.pinned.nicOnlineFlag := by
  have frame : Frame (fun p => ¬ a.nic.cfg.deviceWritable p)
      t.external.ram (complete e a t).1.cpu.external :=
    ena_frame a.nic.cfg a.nic.dev _ (e.rxFrames a.stepNum) (e.nicInput a.stepNum)
  have same (p : Addr) (lo : p.toNat < 0x1600000) :
      ramReadByte (complete e a t).1.cpu.external p = ramReadByte t.external.ram p := by
    refine congrArg (fun x : Option UInt8 => x.getD 0) (frame p ?_)
    rintro (hd | hb)
    · rw [dma] at hd
      exact Nat.not_le_of_lt lo hd.1
    · have bar := Nat.le_trans a.nic.cfg.inPciHole.1 hb.1
      change 0xa8000000 ≤ p.toNat at bar
      omega
  let p := KernelLinkMap.pinned.nicOnlineFlag
  rw [ramReadU32,ramReadU32,same p (by unfold p; decide),same (p+1) (by unfold p; decide),
    same (p+2) (by unfold p; decide),same (p+3) (by unfold p; decide)]

theorem online_of_event (before : Online a)
    (flag : ramReadU32 b.cpu.external KernelLinkMap.pinned.nicOnlineFlag = 1)
    (tick : EventStep a.nic.dev b.nic.dev i ws)
    (queues : ∃ z, (z = a.nic.dev ∨ ∃ up, z = drained a.nic.dev up) ∧ RxFrame z b.nic.dev)
    (paid : EventBudget a.nic.dev) :
    Online b := by
  obtain ⟨_,tx,rx,ht,hr,ts,rs,posts,head,rss,disabled,groups,credits,failed⟩ := before
  have fields :
      b.nic.dev.tx = some tx ∧ b.nic.dev.adminHead = 11 ∧
      b.nic.dev.ctrl.rss = true ∧ b.nic.dev.ctrl.disabled = true ∧
      b.nic.dev.ctrl.groups = 0 ∧ b.nic.dev.ctrl.failed = false ∧
      ∃ j, b.nic.dev.rx = some {rx with head := j} := by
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
  refine ⟨flag,tx,{rx with head := j},tx',rx',ts,rs,posts,head',rss',disabled',
    groups',?_,failed'⟩
  exact tick.online paid credits

theorem online_of_rx (e : PlatformEnv)
    (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma)
    (onl : Online a) (idle : BootIdle a.nic.dev)
    (quiet : barEvents a.nic.cfg a.cpu.external = [])
    (bar : Frame a.nic.cfg.bar0Range.contains a.cpu.external t.external.ram)
    (flag : ramReadU32 t.external.ram KernelLinkMap.pinned.nicOnlineFlag = 1)
    (asyncRx : RxFrame (applyBar0Writes a.nic.cfg a.nic.dev t.external.ram
      (e.nicInput a.stepNum)).nic (complete e a t).1.nic.dev)
    (paid : EventBudget a.nic.dev) (regs : NicBar.AenqRegs a.nic.cfg a.cpu.external) :
    let out := complete e a t
    Online out.1 ∧ BootIdle out.1.nic.dev ∧
      EventStep a.nic.dev out.1.nic.dev (e.nicInput a.stepNum) out.2.deviceJournal := by
  have groups : a.nic.dev.ctrl.groups = 0 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,h,_⟩ := onl
    exact h
  let io := applyBar0Writes a.nic.cfg a.nic.dev t.external.ram (e.nicInput a.stepNum)
  obtain ⟨ok,event,z,kind,keep⟩ := boot_io a.nic.cfg a.nic.dev t.external.ram
    (e.nicInput a.stepNum) dma (Service.Shadow.events_frame quiet (bar.mono fun _ h => h.1))
    groups idle (regs.beforeService bar)
  have log := async_logs a.nic.cfg io.nic io.ram (e.rxFrames a.stepNum)
    (e.nicInput a.stepNum) io.journal
  have tick := event.frame asyncRx log.event
  exact ⟨online_of_event onl ((online_flag dma e t).trans flag) tick ⟨z,kind,keep.trans asyncRx⟩ paid,
    ok.frame asyncRx,tick⟩

end Kernel.Proofs.Direct.DmaRun
