import Kernel.Proofs.ProcessForkReceipt
import Kernel.Proofs.ProcessFilesPhysical

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (lm)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
open ProcessView (User Call nr pid)
open ProcessView.Files (Applied)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {q : Fin 16} {k j : Nat}

def ForkReplay (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) : Prop :=
  let s := Checked.Execution.traceWith e sig b
  ∀ {f p n ip l}, PhysicalEntry LiveQueueVisits w e sig b f p → IssuedCall w e sig b f p n ip →
    (regRax (s f).cpu).toNat = 22 → f < l → (s l).cpu.CPL = 3 → ForkReceipt w e sig b p ip f l

theorem forkLineageOf (replay : ForkReplay w e sig b)
    (boot : Booted pin w e b) (first : FirstUser (traceWith e sig b) k)
    (cov : CoveredPrefix e sig b j) (user : User (traceWith e sig b) j q)
    (big : 3 ≤ q.val) :
    let s := traceWith e sig b
    ∃ p f t, k ≤ f ∧ t < j ∧ Call pin s p f ∧ nr s f = 22 ∧
      Applied s f t ∧ 0 < (s t).cpu.GPR[0].toInt ∧
      (pid s t q).toNat = (s t).cpu.GPR[0].toNat ∧
      pid s t q = pid s j q ∧ (p = 1 ∨ 3 ≤ p.val) ∧
      ∀ u, t ≤ u → u ≤ j → Transport.live ProcessView.link (s u) q ∧ pid s u q = pid s j q := by
  have sim := ProcessBoundary.replay (sig := sig) boot
  have same : ∀ r ≤ j, traceWith e sig b r = Checked.Execution.traceWith e sig b r :=
    fun _ le => sim.state (cov.mono le)
  have cuser : (Checked.Execution.traceWith e sig b j).cpu.CPL = 3 := by
    rw [← same j (Nat.le_refl _)]
    exact user.1
  have land := ProcessBoundary.family.work.physical.user boot (sim.covered.mp cov) cuser
  have dst := (ProcessBoundary.visit boot cov user).2
  have alive : Transport.live lm (Checked.Execution.traceWith e sig b j) q :=
    .inl dst.user.runnable
  obtain ⟨p,f,d,fd,dj,_,entered,number,cap,kernel,free,_,_,keep⟩ :=
    land.pid.history.origin q alive big
  have called : Call pin (traceWith e sig b) p f := by
    unfold Call Transport.entered
    rw [same f (by omega),same (f+1) (by omega)]
    exact entered
  obtain ⟨ent,n,ip,call⟩ := ProcessBoundary.issued boot (cov.mono (by omega : f+1 ≤ j)) called
  obtain ⟨t,m,x,tm,mj,app,_,_,_,_,_,pub⟩ :=
    replay ent call (congrArg BitVec.toNat number) (by omega : f < j) cuser
  obtain ⟨dt,pos,ax⟩ := pub q d fd kernel free (keep (d+1) (by omega) (by omega)).1
  have lineage : ∀ u, t ≤ u → u ≤ j →
      Transport.live ProcessView.link (traceWith e sig b u) q ∧
      pid (traceWith e sig b) u q = pid (traceWith e sig b) j q := by
    intro u lo hi
    obtain ⟨run,id⟩ := keep u (Nat.lt_of_lt_of_le dt lo) hi
    unfold pid
    rw [same u hi,same j (Nat.le_refl _)]
    exact ⟨run,UInt32.toBitVec_inj.mp (BitVec.eq_of_toNat_eq id)⟩
  refine ⟨p,f,t,Nat.le_of_not_lt (fun lt => first.2 f lt called.1),by omega,called,?_,
    physicalApplied sim (cov.mono (by omega)) app,?_,?_,(lineage t (Nat.le_refl _) (by omega)).2,
    ?_,lineage⟩
  · unfold nr
    rw [same f (by omega)]
    exact congrArg BitVec.toNat number
  · rw [same t (by omega)]
    exact pos
  · unfold pid
    rw [same t (by omega)]
    exact ax
  · rcases Nat.lt_or_ge p.val 3 with small | large
    · left
      apply Fin.ext
      change p.val = 1
      apply Classical.byContradiction
      intro other
      exact cap (call.start.origin.roles.restricted (.inl call.start.origin.runnable) small other).2
    · exact .inr large

theorem forkBirthsOf (replay : ForkReplay w e sig b)
    (boot : Booted pin w e b) (first : FirstUser (traceWith e sig b) k)
    (cov : CoveredPrefix e sig b j) (user : User (traceWith e sig b) j q)
    (big : 3 ≤ q.val) :
    let s := traceWith e sig b
    ∃ p f t, k ≤ f ∧ t < j ∧ Call pin s p f ∧ nr s f = 22 ∧
      Applied s f t ∧ 0 < (s t).cpu.GPR[0].toInt ∧
      (pid s t q).toNat = (s t).cpu.GPR[0].toNat ∧
      pid s t q = pid s j q ∧ (p = 1 ∨ 3 ≤ p.val) := by
  obtain ⟨p,f,t,lo,hi,call,num,app,pos,ax,id,role,_⟩ := forkLineageOf replay boot first cov user big
  exact ⟨p,f,t,lo,hi,call,num,app,pos,ax,id,role⟩

end Kernel.Proofs.Direct.ProcessFiles
