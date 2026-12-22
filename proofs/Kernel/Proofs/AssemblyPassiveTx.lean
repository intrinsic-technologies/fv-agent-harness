import Kernel.Proofs.AssemblyDeferredTx
import Kernel.Proofs.RunServiceGuarded
import Kernel.Proofs.AssemblyTracePlan
import Kernel.Proofs.NetRunTx

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DeferredTx
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Proofs.Checked.Ena
open Kernel.Spec.Guarantees.Definitions
open SlotModel.NetRow (SentAt)
open RunService (GuardedCpu Scheduled Registration)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {k i n : Nat} {P : Check} {R : Resume.Post}
  {tr : TraceStates} {ev : TraceEvents}

theorem Retained.input (old : Retained w tr ev k) (no : Tx.txDoorbellWrites (ev k) = [])
    (frame : Frame DmaRun.InputByte (tr k).cpu.external (tr (k+1)).cpu.external) :
    Retained w tr ev (k+1) :=
  old.preserve no fun _ _ hi _ _ => frame.mono fun _ hp => hp.dma hi

theorem Retained.nic (old : Retained w (traceWith e sig b) (obsWith e sig b) k)
    (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (cpu : EgressRun.NicFrame w e sig k (traceWith e sig b k))
    (no : Tx.txDoorbellWrites (obsWith e sig b k) = [])
    (service : RunIngress.ServiceAt e (steppedWith e sig b k)) :
    Retained w (traceWith e sig b) (obsWith e sig b) (k+1) := by
  obtain ⟨_,bus,_⟩ := retired_iff.mp edge
  exact old.input no (((cpu.bus bus).mono fun _ hp => hp.nic).trans (DmaRun.inputs_after hb bus
    (service.targets bus)))

theorem Retained.serviced (old : Retained w (traceWith e sig b) (obsWith e sig b) k)
    (hb : Booted pin w e b) (sched : Scheduled e sig b k (traceWith e sig b k))
    (history : DmaRun.UserHistory (traceWith e sig b) (obsWith e sig b) k)
    (hw : let a := traceWith e sig b k
          DmaRun.UserReady a.nic.cfg a.nic.dev a.cpu.external)
    (debt : EgressRun.UserDebt w (traceWith e sig b) (obsWith e sig b) k (traceWith e sig b k))
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (cpu : EgressRun.NicFrame w e sig k (traceWith e sig b k)) :
    SentAt w e sig b k := by
  let a := traceWith e sig b k
  let u := steppedWith e sig b k
  have nic : u.nic = a.nic := (raised_fields (sig k) a).1
  have ram : u.cpu.external = a.cpu.external := (raised_fields (sig k) a).2.2.2.2.1
  obtain ⟨t,bus,_⟩ := retired_iff.mp edge
  have fr : Frame (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) u.cpu.external t.external.ram := by
    rw [ram]
    exact cpu.bus bus
  have eq := ((DmaRun.locality_at hb sig k u.cpu.external).retired fr).symm
  obtain ⟨_,out,_⟩ := next_trace (b₀ := b) (sig := sig) (k := k) bus.retire
  have frames : (obsWith e sig b k).txFrames = (RunSecurity.service e u u.cpu.external).tx := by
    rw [out]
    exact congrArg RunSecurity.ServiceResult.tx eq
  have result := atService e u (DmaRun.config hb sig k).1 sched.raised
    (by rw [nic]; exact history.read) (by rw [nic]; exact history.muted)
    history.admin.origin.waiting (by rw [nic,ram]; exact hw) (debt.raised (sig k)).readsTx
  rw [← frames,nic,ram] at result
  intro nonempty
  rcases result with no | ⟨p,id,f,origin,sent⟩
  · exact (nonempty no).elim
  obtain ⟨j,owed,pub⟩ := debt.unfetched origin
  have zero : id = 0 := pub.2.2.2.2.2.1
  subst id
  have rank := owed.2.2.2.1
  exact ⟨j,p,f,old j p f owed.1 pub owed.2.2.1 (Nat.le_of_eq rank),
    rank.symm,sent,fun _ => owed⟩

theorem Retained.guarded (old : Retained w (traceWith e sig b) (obsWith e sig b) k)
    (hb : Booted pin w e b) (sched : Scheduled e sig b k (traceWith e sig b k))
    (history : DmaRun.UserHistory (traceWith e sig b) (obsWith e sig b) k)
    (hw : let a := traceWith e sig b k
          DmaRun.UserReady a.nic.cfg a.nic.dev a.cpu.external)
    (debt : EgressRun.UserDebt w (traceWith e sig b) (obsWith e sig b) k (traceWith e sig b k))
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (cpu : GuardedCpu w e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k)) :
    SentAt w e sig b k ∧ RunIngress.ServiceAt e (steppedWith e sig b k) ∧
      Retained w (traceWith e sig b) (obsWith e sig b) (k+1) := by
  obtain ⟨_,bus,_⟩ := retired_iff.mp edge
  have service := history.service hb sched.raised hw debt bus (cpu.nic.bus bus)
  refine ⟨old.serviced hb sched history hw debt edge cpu.nic,service,old.nic hb edge cpu.nic ?_ service⟩
  unfold Tx.txDoorbellWrites
  rw [cpu.empty]
  rfl

theorem Retained.plan (old : Retained w (traceWith e sig b) (obsWith e sig b) i)
    (hb : Booted pin w e b) (actual : traceWith e sig b i = x)
    (cv : CoveredPrefix e sig b i) (dev : Assembly.Device w e sig b i x)
    (reg : Registration e sig b i x) (path : Resume.PlanCost e sig P n i x R)
    (guarded : ∀ {k a c o}, Edge e sig k a c o → P k a c o → GuardedCpu w e sig k a c o) :
    Resume.PlanCost e sig (fun k a c o => P k a c o ∧ SentAt w e sig b k ∧
        RunIngress.ServiceAt e (steppedWith e sig b k)) n i x
      (fun j y => R j y ∧ traceWith e sig b j = y ∧ CoveredPrefix e sig b j ∧
        Span e sig (GuardedCpu w e sig) i x j y ∧ Retained w (traceWith e sig b) (obsWith e sig b) j) := by
  refine path.onTrace (H := fun k a => Span e sig (GuardedCpu w e sig) i x k a ∧
    Retained w (traceWith e sig b) (obsWith e sig b) k) actual cv ⟨.zero _ _,old⟩ ?_
  rintro k a c o edge hit atK cov ⟨prior,held⟩
  obtain ⟨_,atNext,out⟩ := edge.actual atK cov
  subst a c o
  have ctx := dev.guardedInterval hb cv prior reg
  have cpu := guarded edge hit
  obtain ⟨sent,service,next⟩ := held.guarded hb ctx.toScheduled ctx.history ctx.ready ctx.debt edge cpu
  exact ⟨⟨hit,sent,service⟩,prior.snoc edge cpu,next⟩

theorem Retained.publish {p : Nat} {f : ByteArray}
    (start : EgressRun.Submitted w tr ev k p f (k+1)) :
    Retained w tr ev (k+1) := by
  intro j q g lt pub last _
  have tick := start.pub.2.2.2.2.1
  rw [EgressRun.published_succ,tick,List.length_singleton] at last
  have equal : p = q := start.pub.2.2.2.1.trans (Nat.add_right_cancel last)
  subst q
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with earlier | rfl
  · have mono : ∀ t, j+1 ≤ t → Tx.publishedCount ev (j+1) ≤ Tx.publishedCount ev t := by
      intro t lo
      induction lo with
      | refl => exact Nat.le_refl _
      | @step t _ ih => rw [EgressRun.published_succ ev t]; omega
    have before := mono k earlier
    rw [EgressRun.published_succ,pub.2.2.2.2.1,List.length_singleton,
      ← pub.2.2.2.1,← start.pub.2.2.2.1] at before
    omega
  · have same : f = g := (submitted_eq start.pub).symm.trans (submitted_eq pub)
    subst g
    exact start

end Kernel.Proofs.Direct.NetRun.DeferredTx
