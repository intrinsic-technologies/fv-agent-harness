import Kernel.Proofs.DmaRunQuiet
import Kernel.Proofs.DmaRunChange
import Kernel.Proofs.DmaRunBoot

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Proofs.Checked.Ena
open RunSecurity
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
  {k : Nat} {t : BusCpu}

theorem History.step (history : History (traceWith e sig b) (obsWith e sig b) k)
    (hb : Booted pin w e b)
    (rearm : let a := steppedWith e sig b k
             Service.Shadow.Rearmed a.nic.cfg a.nic.dev a.cpu.external)
    (hw : let x := traceWith e sig b k
          UserReady x.nic.cfg x.nic.dev x.cpu.external)
    (debt : EgressRun.UserDebt w (traceWith e sig b) (obsWith e sig b) k (traceWith e sig b k))
    (retired : BusStep e (steppedWith e sig b k) t)
    (frame : Frame (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) (traceWith e sig b k).cpu.external t.external.ram)
    (offline : Tx.nicOffline KernelLinkMap.pinned (traceWith e sig b k) →
      ramReadU32 t.external.ram KernelLinkMap.pinned.nicOnlineFlag = 0) :
    History (traceWith e sig b) (obsWith e sig b) (k+1) := by
  let a := steppedWith e sig b k
  let s := traceWith e sig b
  let o := obsWith e sig b
  have nic : (s k).nic = a.nic := (raised_fields (sig k) (s k)).1.symm
  have ram : (s k).cpu.external = a.cpu.external := (raised_fields (sig k) (s k)).2.2.2.2.1.symm
  have cpu : Frame (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) a.cpu.external t.external.ram := by rw [← ram]; exact frame
  have dma := (config hb sig k).1
  have read : a.nic.dev.ctrl.readRequest = none := by rw [← nic]; exact history.read
  have groups : a.nic.dev.ctrl.groups = 0 := by rw [← nic]; exact history.groups
  have ready : UserReady a.nic.cfg a.nic.dev a.cpu.external := by rw [← nic,← ram]; exact hw
  have reads : EgressRun.ReadsTx a.nic.cfg a.nic.dev a.cpu.external :=
    (debt.raised (sig k)).readsTx
  have tick := quiet e (a := a) dma rearm read groups history.admin.origin.waiting ready reads
  have targets := (history.userHistory.service hb rearm hw debt retired frame).targets retired
  have same := ((locality_at hb sig k a.cpu.external).retired cpu).symm
  obtain ⟨state,obs,_⟩ := next_trace (b₀ := b) (sig := sig) (k := k) retired.retire
  have next : (s (k+1)).nic = (service e a a.cpu.external).nic := by
    unfold s
    rw [state]
    exact congrArg ServiceResult.nic same
  have log : (o k).deviceJournal = Kernel.Proofs.Checked.Platform.scheduledWrites e a := by
    unfold o
    rw [obs]
    exact congrArg ServiceResult.journal same
  have quietBar : barEvents a.nic.cfg t.external.ram = [] :=
    (congrArg ServiceResult.mmio same).trans rearm.events
  have events : (o k).mmioWrites = [] := by
    unfold o
    rw [obs]
    exact quietBar
  have run : Quiet a.nic.cfg (s k).nic.dev a.cpu.external (e.nicInput a.stepNum)
      (s (k+1)).nic.dev (o k).deviceJournal := by
    rw [nic,next,log]
    exact tick
  have inputs : Frame InputByte (s k).cpu.external (s (k+1)).cpu.external :=
    (frame.mono fun _ hp => hp.nic).trans (inputs_after hb retired targets)
  refine ⟨run.prog.read,run.control.groups.trans history.groups,history.event.next run.control,
    history.admin.next ?_ ?_ inputs run.prog ?_ (fun _ live _ => run.control.reply.quiet live) ?_,
    run.prior history.tx⟩
  · rw [nic]
    exact dma
  · rw [next,nic]
    rfl
  · intro down
    unfold Tx.nicOffline
    rw [state]
    exact (online_flag dma e t).trans (offline down)
  · intro head tail live cmd
    have late : 11 ≤ a.nic.dev.adminHead := by rw [← nic]; exact head
    have edge := next_actual (b₀ := b) (sig := sig) (k := k) ⟨_,_,retired.retire⟩
    have bar : Frame a.nic.cfg.bar0Range.contains a.cpu.external t.external.ram := by
      apply cpu.mono
      intro p hp
      right
      have base : a.nic.cfg.mmioBase = w.nicMmioBase := (config hb sig k).2
      rw [← base]
      exact hp
    have pending : TeardownPending (captureStep a.nic.cfg a.nic.dev t.external.ram) := by
      rw [captureStep,quietBar,List.foldl_nil]
      have after := history.admin.origin.waiting.frame dma (cpu.mono fun _ hp => hp.nic)
      exact after.pending dma (ready.frame (bar.mono fun _ hp => hp.bar _))
    exact pending_clear edge dma read groups late
      (fun ev he => by rw [events] at he; contradiction) live cmd retired.ram pending targets

end Kernel.Proofs.Direct.DmaRun
