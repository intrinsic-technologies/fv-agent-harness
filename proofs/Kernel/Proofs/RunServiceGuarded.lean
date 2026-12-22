import Kernel.Proofs.RunServiceAssembly
import Kernel.Proofs.RunServiceRecorded

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {h k j : Nat} {i : Fin 16}
  {v : Addr}

namespace RunService

theorem Runtime.kernelDebt (a : Runtime e sig b h k x)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b k)
    (path : Span e sig (GuardedCpu w e sig) k x j y)
    (registered : EgressRun.Registered x)
    (old : EgressRun.UserDebt w (traceWith e sig b) (obsWith e sig b) k x) :
    Scheduled e sig b j y ∧ CoveredPrefix e sig b j ∧
      DmaRun.History (traceWith e sig b) (obsWith e sig b) j ∧ 11 ≤ y.nic.dev.adminHead ∧
      EgressRun.Registered y ∧ EgressRun.UserDebt w (traceWith e sig b) (obsWith e sig b) j y := by
  obtain ⟨r,rx⟩ := a.toResident.receiver
  refine (path.fold (fun l z => Active e sig b r [] l z ∧
      Scheduled e sig b l z ∧ CoveredPrefix e sig b l ∧
      DmaRun.History (traceWith e sig b) (obsWith e sig b) l ∧ 11 ≤ z.nic.dev.adminHead ∧
      EgressRun.Registered z ∧ EgressRun.UserDebt w (traceWith e sig b) (obsWith e sig b) l z)
    ⟨rx,a.toScheduled,cov,a.history,a.head,registered,old⟩ ?_).2
  rintro l u v obs ⟨active,pre,covered,history,head,regs,debt⟩ edge s
  have safe := s.toQuietCpu.preserves
  have tick : Span e sig (fun n x y o =>
      DmaRun.Protected e sig n x y o ∧ DmaRun.KernelCheck e sig n x y o) l u (l+1) v :=
    .snoc (.zero _ _) edge ⟨s.protect,active.kernelCheck edge safe⟩
  have next := history.through hb pre.actual covered head tick
  exact ⟨(active.edge edge safe).1,pre.through tick,(edge.actual pre.actual covered).1,next.1,
    Nat.le_trans head next.2,regs.edge edge s.register,
    debt.quiet hb pre history active.ready edge s.nic (s.offline edge pre.dma)⟩

structure ServiceInterval (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (x : PlatformState) (j : Nat) (y : PlatformState) : Prop
    extends Scheduled e sig b j y where
  covered : CoveredPrefix e sig b j
  registration : Registration e sig b j y
  history : DmaRun.UserHistory (traceWith e sig b) (obsWith e sig b) j
  ready : DmaRun.UserReady y.nic.cfg y.nic.dev y.cpu.external
  debt : EgressRun.UserDebt w (traceWith e sig b) (obsWith e sig b) j y
  steps : Span e sig (Preserves e sig) k x j y
  finish : Frame CounterBytes x.cpu.external y.cpu.external → Assembly.Device w e sig b j y

theorem Unused.guardedInterval (a : Unused e sig b k x) (hb : Booted pin w e b)
    (cov : CoveredPrefix e sig b k) (path : Span e sig (GuardedCpu w e sig) k x j y) :
    ServiceInterval w e sig b k x j y := by
  have post := a.through hb path fun s => s.empty
  exact ⟨post.toScheduled,(path.traced a.actual cov).1,.inl post,post.history,post.ready,
    .idle post.device.tail post.device.pending,
    path.map (fun _ _ _ _ _ s => s.toQuietCpu.preserves),fun _ => .offline post⟩

end RunService

namespace Assembly.Device
open RunService (Registration GuardedCpu DriverWord ServiceInterval)
open SlotModel.Schedule (ChangeBytes Changed VisitStep)

theorem guardedInterval (a : Device w e sig b k x) (hb : Booted pin w e b)
    (cov : CoveredPrefix e sig b k) (path : Span e sig (GuardedCpu w e sig) k x j y)
    (reg : Registration e sig b k x) : ServiceInterval w e sig b k x j y := by
  have down := GuardedCpu.offlineSpan path a.scheduled.dma
  cases a with
  | offline s => exact s.guardedInterval hb cov path
  | online s =>
    have r := s.interval hb cov path fun step => step.toQuietCpu
    refine ⟨r.toScheduled,r.covered,reg.through hb path (fun step => step.toQuietCpu),
      r.idle.history.userHistory,r.ready,.idle r.device.tail r.device.pending,r.steps,?_⟩
    exact fun fr => .online (r.finish fr down)
  | teardown s debt =>
    rcases reg with off | regs
    · exact off.guardedInterval hb cov path
    obtain ⟨sc,cv,hist,head,post,tx⟩ := s.kernelDebt hb cov path regs debt
    have steps := path.map (Q := RunService.Preserves e sig) fun _ _ _ _ _ t =>
      t.toQuietCpu.preserves
    obtain ⟨_,rx⟩ := s.toResident.receiver
    refine ⟨sc,cv,.inr post,hist.userHistory,(rx.through steps).1.ready,tx,steps,?_⟩
    intro fr
    have resident := s.toResident.through steps fr down
    exact .teardown ⟨resident,hist,head⟩ tx

theorem guarded (a : Device w e sig b k x) (hb : Booted pin w e b)
    (cov : CoveredPrefix e sig b k) (path : Span e sig (GuardedCpu w e sig) k x j y)
    (fr : Frame DriverWord x.cpu.external y.cpu.external) (reg : Registration e sig b k x) :
    Device w e sig b j y ∧ Registration e sig b j y := by
  have cut := a.guardedInterval hb cov path reg
  exact ⟨cut.finish (fr.mono fun _ hp => .inl hp),cut.registration⟩

theorem change (a : Device w e sig b k x) (hb : Booted pin w e b)
    (cov : CoveredPrefix e sig b k)
    (path : Span e sig (Schedule.Logged e sig (Schedule.ChangeDetail w e sig i)) k x j y)
    (out : Changed w e i v x y) (reg : Registration e sig b k x) :
    Device w e sig b j y ∧ Registration e sig b j y :=
  a.guarded hb cov (path.map fun _ _ _ _ _ p => .recordedChange hb.1 hb.2.1 p)
    (out.frame.mono fun _ hp => ChangeBytes.driver i hp) reg

theorem visitInterval (a : Device w e sig b k x) (hb : Booted pin w e b)
    (cov : CoveredPrefix e sig b k)
    (path : Span e sig (Schedule.Logged e sig (VisitStep w e sig i)) k x j y)
    (reg : Registration e sig b k x) : ServiceInterval w e sig b k x j y :=
  a.guardedInterval hb cov (path.map fun _ _ _ _ _ p => .recordedVisit hb.1 hb.2.1 p) reg

end Assembly.Device
end Kernel.Proofs.Direct
