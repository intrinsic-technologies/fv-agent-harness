import Kernel.Proofs.DmaRunInactive
import Kernel.Proofs.DmaRunUser
import Kernel.Proofs.EgressRunStartup

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Proofs.Checked.Ena
open NetRun.Destroy (NoUserReply)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b x y : PlatformState}
  {i j k : Nat} {s : TraceStates} {o : TraceEvents} {t : BusCpu}

structure Idle (s : TraceStates) (o : TraceEvents) (k : Nat) : Prop where
  history : History s o k
  head : 11 ≤ (s k).nic.dev.adminHead
  empty : (s k).nic.dev.ctrl.adminTail = none
  prior : NoUserReply s o k

theorem Idle.first (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) k)
    (before : EgressRun.BeforeTx e sig b k (traceWith e sig b k))
    (read : (traceWith e sig b k).nic.dev.ctrl.readRequest = none)
    (empty : (traceWith e sig b k).nic.dev.ctrl.adminTail = none)
    (onl : Hardware (traceWith e sig b k).nic.dev)
    (paid : EventBudget (traceWith e sig b k).nic.dev) :
    Idle (traceWith e sig b) (obsWith e sig b) k ∧
      EgressRun.UserDebt w (traceWith e sig b) (obsWith e sig b) k (traceWith e sig b k) := by
  have idle : BootIdle (traceWith e sig b k).nic.dev :=
    ⟨read,empty,before.idle.1,before.idle.2.1⟩
  have pair := History.first (w := w) first idle (.inl onl) before.cq.prior paid
  obtain ⟨_,_,_,_,_,_,_,head,_⟩ := onl
  exact ⟨⟨pair.1,Nat.le_of_eq head.symm,empty,.first first⟩,pair.2⟩

def KernelData : Check := fun _ a _ obs =>
  a.cpu.CPL = 0 ∧ ∀ u ∈ obs.mmioWrites, DataDoor u

def Protected (e : PlatformEnv) (sig : SignalSchedule) : Check := fun k a z obs =>
  KernelData k a z obs ∧
  ∀ t, BusStep e (raiseSignal (sig k) a) t → Protect a t.external.ram

theorem Idle.step (h : Idle (traceWith e sig b) (obsWith e sig b) k)
    (hb : Booted pin w e b) (step : BusStep e (steppedWith e sig b k) t)
    (priv : (traceWith e sig b k).cpu.CPL = 0)
    (events : ∀ u ∈ (obsWith e sig b k).mmioWrites, DataDoor u) :
    Idle (traceWith e sig b) (obsWith e sig b) (k+1) ∧
    adminView (traceWith e sig b (k+1)).nic.dev = adminView (traceWith e sig b k).nic.dev := by
  obtain ⟨hist,same⟩ := h.history.idle hb step priv h.head events h.empty
  have head := congrArg Ena.Device.adminHead same
  have tail := congrArg (fun a => a.ctrl.adminTail) same
  refine ⟨⟨hist,Nat.le_trans h.head (Nat.le_of_eq head.symm),tail.trans h.empty,
    h.prior.step ?_⟩,same⟩
  rw [priv]
  intro bad
  contradiction

theorem Idle.through (h : Idle (traceWith e sig b) (obsWith e sig b) i)
    (hb : Booted pin w e b) (start : traceWith e sig b i = x) (cover : CoveredPrefix e sig b i)
    (path : Span e sig KernelData i x j y) :
    Idle (traceWith e sig b) (obsWith e sig b) j ∧ adminView y.nic.dev = adminView x.nic.dev := by
  have out := path.fold (fun k z => traceWith e sig b k = z ∧ CoveredPrefix e sig b k ∧
    Idle (traceWith e sig b) (obsWith e sig b) k ∧ adminView z.nic.dev = adminView x.nic.dev)
    ⟨start,cover,h,rfl⟩ (by
      rintro k a z obs ⟨atK,cov,pre,same⟩ edge ⟨priv,events⟩
      obtain ⟨cov',atZ,atObs⟩ := edge.actual atK cov
      subst a
      obtain ⟨_,cpu,_⟩ := retired_iff.mp edge
      have current : ∀ u ∈ (obsWith e sig b k).mmioWrites, DataDoor u := by
        rw [atObs]; exact events
      obtain ⟨after,eq⟩ := pre.step hb cpu priv current
      rw [atZ] at eq
      exact ⟨atZ,cov',after,eq.trans same⟩)
  exact out.2.2

theorem History.through (h : History (traceWith e sig b) (obsWith e sig b) i)
    (hb : Booted pin w e b) (start : traceWith e sig b i = x) (cover : CoveredPrefix e sig b i)
    (head : 11 ≤ x.nic.dev.adminHead)
    (path : Span e sig (fun l a z obs =>
      Protected e sig l a z obs ∧ KernelCheck e sig l a z obs) i x j y) :
    History (traceWith e sig b) (obsWith e sig b) j ∧ x.nic.dev.adminHead ≤ y.nic.dev.adminHead := by
  have out := path.fold (fun k z => traceWith e sig b k = z ∧ CoveredPrefix e sig b k ∧
    History (traceWith e sig b) (obsWith e sig b) k ∧ x.nic.dev.adminHead ≤ z.nic.dev.adminHead)
    ⟨start,cover,h,Nat.le_refl _⟩ (by
      rintro k a z obs ⟨atK,cov,pre,le⟩ edge ⟨⟨⟨priv,events⟩,guard⟩,ready⟩
      obtain ⟨cov',atZ,atObs⟩ := edge.actual atK cov
      subst a
      obtain ⟨t,cpu,_⟩ := retired_iff.mp edge
      have current : ∀ u ∈ (obsWith e sig b k).mmioWrites, DataDoor u := by
        rw [atObs]; exact events
      obtain ⟨after,le'⟩ := pre.kernel hb cpu priv (Nat.le_trans head le) current (guard t cpu) (ready t cpu)
      rw [atZ] at le'
      exact ⟨atZ,cov',after,Nat.le_trans le le'⟩)
  exact out.2.2

end Kernel.Proofs.Direct.DmaRun
