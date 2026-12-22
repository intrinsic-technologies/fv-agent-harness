import Kernel.Proofs.RunServiceReturn
import Kernel.Proofs.RunServiceTrap
import Kernel.Proofs.UserRunIssued
import Kernel.Proofs.DmaRunStep

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions RunSecurity
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {I : Invariant} {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld}
  {b x d y : PlatformState} {k h : Nat} {o r : StepObs} {i : Fin 16}
  {t : BusCpu}

theorem Scheduled.raised (a : Scheduled e sig b k x) :
    let u := steppedWith e sig b k
    Service.Shadow.Rearmed u.nic.cfg u.nic.dev u.cpu.external := by
  change Service.Shadow.Rearmed (raiseSignal (sig k) (traceWith e sig b k)).nic.cfg
    (raiseSignal (sig k) (traceWith e sig b k)).nic.dev
    (raiseSignal (sig k) (traceWith e sig b k)).cpu.external
  rw [a.actual,(raised_fields _ _).1,(raised_fields _ _).2.2.2.2.1]
  exact a.armed

variable [Kernel.Proofs.NetworkConfig]

theorem Runtime.retire (a : Runtime e sig b h k x) (hb : Booted pin w e b)
    (debt : EgressRun.UserDebt w (traceWith e sig b) (obsWith e sig b) k x)
    (ret : UserRun.Retired w e sig k x i t) :
    Runtime e sig b h (k+1) (complete e (raiseSignal (sig k) x) t).1 := by
  have atK := a.actual
  subst x
  have history := a.history.step hb a.toScheduled.raised a.toResident.ready debt ret.step ret.writes.nic
    fun down => (DmaRun.user_flag hb.1 ret.writes).trans down
  have obs : (obsWith e sig b k).mmioWrites = [] := by
    rw [(next_trace (b₀ := b) (sig := sig) (k := k) ret.step.retire).2.1]
    exact UserRun.mmio_empty hb.1 a.armed.events ret.writes
  have head := a.history.user_head_at hb ret.step obs
  have post := a.toResident.user hb.1 ret
  refine ⟨post,history,?_⟩
  rw [← post.actual]
  exact Nat.le_trans a.head head

theorem Between.noReply (a : Between e sig b h k x) (hb : Booted pin w e b)
    (ret : UserRun.Retired w e sig k x i t) :
    Dma.otherWrites (obsWith e sig b k).deviceJournal = [] := by
  have atK := a.actual
  subst x
  let u := steppedWith e sig b k
  have nic : u.nic = (traceWith e sig b k).nic := (raised_fields _ _).1
  have read : u.nic.dev.ctrl.readRequest = none := by rw [nic,a.idle.history.read]
  have groups : u.nic.dev.ctrl.groups = 0 := by rw [nic,a.idle.history.groups]
  have empty : u.nic.dev.ctrl.adminTail = none := by rw [nic,a.idle.empty]
  have ready : DmaRun.UserReady u.nic.cfg u.nic.dev u.cpu.external := by
    rw [nic,show u.cpu.external = (traceWith e sig b k).cpu.external from
      (raised_fields _ _).2.2.2.2.1]
    exact a.toResident.ready
  have ctrl := (DmaRun.service_result (a := u) e (DmaRun.config hb sig k).1
    a.toScheduled.raised read (.inl groups) a.idle.history.admin.origin.waiting ready
    ((a.debt (w := w)).raised (sig k)).readsTx).1
  have same := ((DmaRun.locality_at hb sig k u.cpu.external).retired ret.writes.raised).symm
  have log : (obsWith e sig b k).deviceJournal = Kernel.Proofs.Checked.Platform.scheduledWrites e u := by
    rw [(next_trace (b₀ := b) (sig := sig) (k := k) ret.step.retire).2.1]
    exact congrArg ServiceResult.journal same
  rw [log]
  rcases ctrl.reply with none | ⟨_,_,live,_⟩
  · exact none
  · rw [empty] at live
    contradiction

theorem Between.retire (a : Between e sig b h k x) (hb : Booted pin w e b)
    (ret : UserRun.Retired w e sig k x i t) :
    Between e sig b h (k+1) (complete e (raiseSignal (sig k) x) t).1 := by
  have post := a.runtime.retire hb a.debt ret
  have q := a.device.edge a.dma ret.step.retire
    (UserRun.mmio_empty hb.1 a.armed.events ret.writes)
  refine ⟨post.toResident,⟨post.history,?_,?_,a.idle.prior.step fun _ => a.noReply hb ret⟩,
    q.tail,q.pending⟩
  · rw [post.actual]
    exact post.head
  · rw [post.actual]
    exact q.admin

theorem Runtime.roundTrip (a : Runtime e sig b h k x)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b k)
    (debt : EgressRun.UserDebt w (traceWith e sig b) (obsWith e sig b) k x)
    (irq : RunNmi.UserRoundTrip i w e sig k x d y o r) : Runtime e sig b h (k+2) y := by
  have arrival := a.retire hb debt irq.retired
  have eq := (PlatformStepResult.next.inj (irq.retired.step.retire.symm.trans irq.trip.enter)).1
  rw [eq] at arrival
  exact arrival.driver hb (irq.trip.enter.actual a.actual cov).1 (DriverStep.nmi irq)

theorem Between.fault (a : Between e sig b h k x)
    (atK : At I w e sig b k x) (src : UserRun.AtUser w sig k i x)
    (ret : UserRun.Retired w e sig k x i t)
    (trap : UserRun.AtTrap w sig (k+1) i (complete e (raiseSignal (sig k) x) t).1) :
    let z := complete e (raiseSignal (sig k) x) t
    ∃ v, UserFault.Hardware v ∧ Resume.PlanCost e sig (SlotModel.TrapLanding.UserStep w e sig)
      (SlotModel.TrapLanding.cost v) (k+1) z.1 (fun j y =>
        SlotModel.TrapLanding.Dispatched w e i v z.1 y ∧ Between e sig b h j y) := by
  have edge : Edge e sig k x (complete e (raiseSignal (sig k) x) t).1
      (complete e (raiseSignal (sig k) x) t).2 := ret.step.retire
  have ctx := SlotModel.TrapLanding.Context.after ret atK src.conditions.toSupport trap.trap
  exact (a.retire atK.boot ret).dispatch atK.boot (edge.actual a.actual atK.covered).1
    ctx trap.trap trap.saved

end Kernel.Proofs.Direct.RunService
