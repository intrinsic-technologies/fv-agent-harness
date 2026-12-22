import Kernel.Proofs.DmaRunChange
import Kernel.Proofs.RunService
import Kernel.Proofs.EgressRunDebt

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Proofs.Checked.Ena
open RunSecurity Kernel.Spec.PageTable
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {k : Nat} {t : BusCpu}

theorem device_at (hb : Booted pin w e b)
    (rearm : let a := steppedWith e sig b k
             Service.Shadow.Rearmed a.nic.cfg a.nic.dev a.cpu.external)
    (maps : ∀ slot, userMappingsConfined (traceWith e sig b k) slot)
    (history : UserHistory (traceWith e sig b) (obsWith e sig b) k)
    (debt : EgressRun.UserDebt w (traceWith e sig b) (obsWith e sig b) k (traceWith e sig b k))
    (ready : let x := traceWith e sig b k
             UserReady x.nic.cfg x.nic.dev x.cpu.external)
    (step : BusStep e (steppedWith e sig b k) t)
    (frame : Frame (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) (traceWith e sig b k).cpu.external t.external.ram) :
    DeviceRule w e sig b k (steppedWith e sig b k) := by
  let a := steppedWith e sig b k
  let s := traceWith e sig b
  let o := obsWith e sig b
  have nic : (s k).nic = a.nic := (raised_fields (sig k) (s k)).1.symm
  have ram : (s k).cpu.external = a.cpu.external := (raised_fields (sig k) (s k)).2.2.2.2.1.symm
  have cpu : Frame (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) a.cpu.external t.external.ram := by rw [← ram]; exact frame
  have dma := (config hb sig k).1
  have read : a.nic.dev.ctrl.readRequest = none := by rw [← nic]; exact history.read
  have muted : Muted a.nic.dev := by rw [← nic]; exact history.muted
  have hw : UserReady a.nic.cfg a.nic.dev a.cpu.external := by rw [← nic,← ram]; exact ready
  have valid : EgressRun.UserDebt w s o k a := debt.raised (sig k)
  have admin := history.admin.origin
  have localService := locality_at hb sig k a.cpu.external
  have frames : (o k).txFrames = (service e a a.cpu.external).tx := by
    obtain ⟨_,obs,_⟩ := next_trace (b₀ := b) (sig := sig) (k := k) step.retire
    unfold o
    rw [obs]
    exact congrArg ServiceResult.tx (localService.retired cpu).symm
  have prior : PriorTx o k a.nic.dev.ctrl.txCompleted := by rw [← nic]; exact history.tx
  have support := scheduled_support hb sig k maps
  obtain ⟨control,paid⟩ := service_result e (a := a) dma rearm read muted admin.waiting hw valid.readsTx
  refine ⟨localService,⟨fun x hx => (support x hx).1,fun x hx => (support x hx).2,
    RunService.receive e a dma rearm.events hw.rx,?_,?_,?_⟩,?_⟩
  · exact control.reply.admin dma nic ram history.admin hw.admin
  · exact control.residual (congrArg NicState.dev nic) muted history.event
  · exact paid.tx (congrArg NicState.cfg nic) ram frames prior
      (fun _ _ h => valid.fetched h) (fun _ _ _ h => valid.unfetched h)
  · intro m change
    exact noninterference hb rearm read muted admin hw valid.readsTx
      (fun _ _ _ h => valid.unfetched h) change

end Kernel.Proofs.Direct.DmaRun
