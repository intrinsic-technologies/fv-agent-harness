import Kernel.Proofs.EgressRunDebtNext
import Kernel.Proofs.EgressRunDebtCpu
import Kernel.Proofs.RunServiceScheduled
import Kernel.Proofs.DmaRunAdminOpen
import Kernel.Proofs.DmaRunSqStatus
import Kernel.Proofs.DmaRunHistory
import Kernel.Proofs.DmaRunPollInputs

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.EgressRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Proofs.Checked.Ena
open Kernel.Spec.Guarantees.Definitions RunSecurity
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k : Nat} {o : StepObs}

theorem UserDebt.serviced
    (a : UserDebt w (traceWith e sig b) (obsWith e sig b) k x)
    (hb : Booted pin w e b) (pre : RunService.Scheduled e sig b k x)
    (edge : Edge e sig k x y o) (cpu : NicFrame w e sig k x)
    (down : Tx.nicOffline KernelLinkMap.pinned x → Tx.nicOffline KernelLinkMap.pinned y)
    (serviceAt : RunIngress.ServiceAt e (raiseSignal (sig k) x))
    (update : let u := raiseSignal (sig k) x
              let z := RunSecurity.service e u u.cpu.external
              DebtUpdate u.nic.cfg u.nic.dev u.cpu.external z.nic.dev z.tx) :
    UserDebt w (traceWith e sig b) (obsWith e sig b) (k+1) y := by
  have current := pre.actual
  subst x
  let u := steppedWith e sig b k
  let tr := traceWith e sig b
  let obs := obsWith e sig b
  have nic : u.nic = (tr k).nic := (raised_fields (sig k) (tr k)).1
  have ram : u.cpu.external = (tr k).cpu.external := (raised_fields (sig k) (tr k)).2.2.2.2.1
  obtain ⟨t,bus,rfl,rfl⟩ := retired_iff.mp edge
  have fr := cpu.bus bus
  have before : Frame (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) u.cpu.external t.external.ram := by
    rw [ram]
    exact fr
  have eq := ((DmaRun.locality_at hb sig k u.cpu.external).retired before).symm
  obtain ⟨atY,out,_⟩ := next_trace (b₀ := b) (sig := sig) (k := k) bus.retire
  have inputs : Frame DmaRun.InputByte (tr k).cpu.external (tr (k+1)).cpu.external :=
    (fr.mono fun _ hp => .inl (DmaRun.input_dma _ hp)).trans
      (DmaRun.inputs_after hb bus (serviceAt.targets bus))
  have after : (tr (k+1)).nic = (RunSecurity.service e u u.cpu.external).nic := by
    unfold tr
    rw [atY]
    exact congrArg ServiceResult.nic eq
  have frames : (obs k).txFrames = (RunSecurity.service e u u.cpu.external).tx := by
    unfold obs
    rw [out]
    exact congrArg ServiceResult.tx eq
  have quiet : (obs k).mmioWrites = [] := by
    unfold obs
    rw [out]
    apply (congrArg ServiceResult.mmio eq).trans
    change barEvents u.nic.cfg u.cpu.external = []
    rw [nic,ram]
    exact pre.armed.events
  have conf : (tr (k+1)).nic.cfg = (tr k).nic.cfg := by
    rw [after]
    change u.nic.cfg = (tr k).nic.cfg
    exact congrArg NicState.cfg nic
  rw [← atY] at down ⊢
  apply a.next quiet down _ conf pre.dma inputs
  change DebtUpdate (tr k).nic.cfg (tr k).nic.dev (tr k).cpu.external
    (tr (k+1)).nic.dev (obs k).txFrames
  rw [after,frames,← nic,← ram]
  exact update

theorem UserDebt.quiet
    (pre : UserDebt w (traceWith e sig b) (obsWith e sig b) k x)
    (hb : Booted pin w e b) (scheduled : RunService.Scheduled e sig b k x)
    (history : DmaRun.History (traceWith e sig b) (obsWith e sig b) k)
    (ready : DmaRun.UserReady x.nic.cfg x.nic.dev x.cpu.external)
    (edge : Edge e sig k x y o) (cpu : NicFrame w e sig k x)
    (down : Tx.nicOffline KernelLinkMap.pinned x → Tx.nicOffline KernelLinkMap.pinned y) :
    UserDebt w (traceWith e sig b) (obsWith e sig b) (k+1) y := by
  have atX := scheduled.actual
  subst x
  let u := steppedWith e sig b k
  have nic : u.nic = (traceWith e sig b k).nic := (raised_fields (sig k) _).1
  have ram : u.cpu.external = (traceWith e sig b k).cpu.external :=
    (raised_fields (sig k) _).2.2.2.2.1
  have dma : u.nic.cfg.dma = c6iMetalLayout.nicDma := (DmaRun.config hb sig k).1
  have read : u.nic.dev.ctrl.readRequest = none := by rw [nic,history.read]
  have groups : u.nic.dev.ctrl.groups = 0 := by rw [nic,history.groups]
  have hw : DmaRun.UserReady u.nic.cfg u.nic.dev u.cpu.external := by rw [nic,ram]; exact ready
  have wait : DmaRun.Waiting u.nic.cfg u.nic.dev u.cpu.external := history.admin.origin.waiting
  have arm : Service.Shadow.Rearmed u.nic.cfg u.nic.dev u.cpu.external := by
    rw [nic,ram]
    exact scheduled.armed
  apply pre.serviced hb scheduled edge cpu down
  · obtain ⟨t,bus,_,_⟩ := retired_iff.mp edge
    exact history.userHistory.service hb arm ready pre bus (cpu.bus bus)
  apply DebtUpdate.service e u dma arm read groups wait hw (pre.raised (sig k)).readsTx
  let s := prepareService u.nic.cfg u.nic.dev u.cpu.external (e.nicInput u.stepNum) []
  change SqActive u.nic.dev → s.nic.ctrl.txTail = none ∨ SqActive s.nic
  intro chk
  have openAQ : DmaRun.AdminOpen u.nic.dev := by
    rw [nic]
    exact DmaRun.admin_open_at hb sig k
  rcases DmaRun.prepared_sq dma hw.admin arm.events read wait chk.2 (e.nicInput u.stepNum)
    openAQ with
    gone | ⟨eq,remain⟩
  · exact .inl gone
  · exact .inr ⟨eq.trans chk.1,remain⟩

end Kernel.Proofs.Direct.EgressRun
