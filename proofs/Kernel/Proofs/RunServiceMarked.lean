import Kernel.Proofs.RunServiceAcq
import Kernel.Proofs.RunServiceRetire

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions RunSecurity
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {I : Invariant} {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld}
  {b x y d : PlatformState} {k j h : Nat} {o r : StepObs} {K : Check}
  {t : BusCpu} {i : Fin 16} {Q : View → Prop}

theorem Marked.first (a : Initialized e sig b k x)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) k) (words : Counters x.cpu.external 0)
    (markers : DmaRun.Markers x.cpu.external) :
    Marked e sig b 0 k x ∧ EgressRun.UserDebt w (traceWith e sig b) (obsWith e sig b) k x := by
  obtain ⟨pre,debt⟩ := Between.first (w := w) a first words
  exact ⟨⟨pre,markers⟩,debt⟩

theorem Marked.retire (a : Marked e sig b h k x) (hb : Booted pin w e b)
    (ret : UserRun.Retired w e sig k x i t) :
    Marked e sig b h (k+1) (complete e (raiseSignal (sig k) x) t).1 := by
  refine ⟨a.toBetween.retire hb ret,a.keep (.snoc (.zero _ _) ret.step.retire ?_)⟩
  obtain ⟨_,rx⟩ := a.toResident.receiver
  exact ⟨(CpuDma.user ret).acq (UserRun.mmio_empty hb.1 a.armed.events ret.writes),
    rx.stepTargets ret.step.retire (rx.scheduled.userStep hb.1 ret.step ret.writes)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Marked.keepSafe (a : Marked e sig b h k x)
    (path : Span e sig K k x j y)
    (check : ∀ {l u v obs}, K l u v obs → AcqSafe e sig l u v obs ∧ Preserves e sig l u v obs) :
    DmaRun.Markers y.cpu.external := by
  obtain ⟨_,rx⟩ := a.toResident.receiver
  exact a.keep (rx.acqChecks path check)

theorem Marked.through (a : Marked e sig b h k x)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b k)
    (path : Span e sig K k x j y)
    (check : ∀ {l u v obs}, K l u v obs → u.cpu.CPL = 0 ∧ obs.mmioWrites = [] ∧
      CpuDma e sig l u ∧ EgressRun.RegisterStep e sig l u v obs)
    (frame : Frame CounterBytes x.cpu.external y.cpu.external)
    (down : Tx.nicOffline KernelLinkMap.pinned x → Tx.nicOffline KernelLinkMap.pinned y) :
    Marked e sig b h j y := by
  refine ⟨a.toBetween.through hb cov path ?_ frame down,a.keepSafe path ?_⟩
  · intro l u v obs tick
    obtain ⟨priv,none,cpu,reg⟩ := check tick
    exact ⟨priv,cpu.preserves none reg,none⟩
  · intro l u v obs tick
    obtain ⟨_,none,cpu,reg⟩ := check tick
    exact ⟨cpu.acq none,cpu.preserves none reg⟩

theorem Marked.kernel (a : Marked e sig b h k x)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b k)
    (path : Span e sig (SlotModel.KernelChecked w e sig) k x j y)
    (frame : Frame CounterBytes x.cpu.external y.cpu.external)
    (down : Tx.nicOffline KernelLinkMap.pinned x → Tx.nicOffline KernelLinkMap.pinned y) :
    Marked e sig b h j y :=
  a.through hb cov path (fun hit => ⟨hit.priv.1,hit.live.quiet.2.2,.kernel hit,.kernel hit⟩) frame down

theorem Marked.driver (a : Marked e sig b h k x)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b k)
    (path : Span e sig (DriverStep e sig) k x j y) : Marked e sig b h j y :=
  ⟨a.toBetween.driver hb cov path,a.keepSafe path fun chk =>
    ⟨chk.cpu.acq chk.empty,chk.cpu.preserves chk.empty chk.register⟩⟩

theorem Marked.roundTrip (a : Marked e sig b h k x)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b k)
    (irq : RunNmi.UserRoundTrip i w e sig k x d y o r) : Marked e sig b h (k+2) y := by
  have arrival := a.retire hb irq.retired
  have eq := (PlatformStepResult.next.inj (irq.retired.step.retire.symm.trans irq.trip.enter)).1
  rw [eq] at arrival
  exact arrival.driver hb (irq.trip.enter.actual a.actual cov).1 (DriverStep.nmi irq)

theorem Marked.fault (a : Marked e sig b h k x)
    (atK : At I w e sig b k x) (src : UserRun.AtUser w sig k i x)
    (ret : UserRun.Retired w e sig k x i t)
    (trap : UserRun.AtTrap w sig (k+1) i (complete e (raiseSignal (sig k) x) t).1) :
    let z := complete e (raiseSignal (sig k) x) t
    ∃ v, UserFault.Hardware v ∧ Resume.PlanCost e sig (SlotModel.TrapLanding.UserStep w e sig)
      (SlotModel.TrapLanding.cost v) (k+1) z.1 (fun j y =>
        SlotModel.TrapLanding.Dispatched w e i v z.1 y ∧ Marked e sig b h j y) := by
  obtain ⟨v,hv,plan⟩ := a.toBetween.fault atK src ret trap
  refine ⟨v,hv,?_⟩
  apply plan.history.weaken
  rintro j y ⟨path,_,done,owner⟩
  exact ⟨done,owner,(a.retire atK.boot ret).keepSafe path fun hit =>
    ⟨(CpuDma.userTrap hit).acq hit.live.quiet.2.2,.userTrap hit⟩⟩

end Kernel.Proofs.Direct.RunService
