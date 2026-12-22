import Kernel.Proofs.ProcessBoundary
import Kernel.Proofs.ProcessForkReplay
import Kernel.Proofs.ProcessFilesResult

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun (pidCounter pidOf)
open ProcessRun (field lm field_load)
open ProcessView.Files (Applied)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 580000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {h t u : Nat} {i q : Fin 16}

theorem forkCounterCut (boot : Booted pin w e b) (cov : CoveredPrefix e sig b u)
    (fork : Transport.entered pin (traceWith e sig b) h i)
    (num : (regRax (traceWith e sig b h).cpu).toNat = 22)
    (lt : h < u) (user : (traceWith e sig b u).cpu.CPL = 3) :
    let s := traceWith e sig b
    ∃ t, Applied s h t ∧ ProcessFiles.ForkPublication s h t ∧
      (0 < (s t).cpu.GPR[0].toInt →
        (s t).cpu.GPR[0].toNat = pidCounter (s h) ∧
        ∃ c m, h < m ∧ m ≤ u ∧ Transport.live lm (s m) c ∧
          pidOf (s m) c = (s t).cpu.GPR[0].toNat) := by
  have sim := ProcessBoundary.replay (sig := sig) boot
  have actual := sim.covered.mpr cov
  have call : ProcessView.Call pin (Kernel.Spec.Execution.traceWith e sig b) i h := by
    unfold ProcessView.Call Transport.entered
    rw [sim.state (actual.mono (Nat.le_of_lt lt)),sim.state (actual.mono lt)]
    exact fork
  obtain ⟨entry,_,_,issue⟩ := ProcessBoundary.issued boot (actual.mono lt) call
  obtain ⟨r,m,a,rm,mu,app,_,_,ans,_,born,pub⟩ :=
    ProcessFiles.forkReceipt entry issue num lt user
  refine ⟨r,app,pub,?_⟩
  intro positive
  obtain ⟨v,_,same,pid,child,_⟩ := born positive
  have id : pidOf (traceWith e sig b m) v = (traceWith e sig b r).cpu.GPR[0].toNat :=
    (congrArg UInt32.toNat same).symm.trans pid
  have counter : pidOf a v = pidCounter (traceWith e sig b h) :=
    congrArg BitVec.toNat ((field_load a v (off := 692) (by decide)).symm.trans child.id)
  have live : Transport.live lm a v := .inl child.runnable
  rw [← ans.actual] at counter live
  exact ⟨id.symm.trans counter,v,m,Nat.lt_trans app.order rm,mu,live,id⟩

theorem forkOrigin (boot : Booted pin w e b) (cov : CoveredPrefix e sig b u)
    (fork : Transport.entered pin (traceWith e sig b) h i)
    (num : (regRax (traceWith e sig b h).cpu).toNat = 22)
    (app : Applied (traceWith e sig b) h t)
    (positive : 0 < (traceWith e sig b t).cpu.GPR[0].toInt)
    (tu : t < u) (large : 3 ≤ q.val)
    (user : ProcessView.User (traceWith e sig b) u q)
    (same : pidOf (traceWith e sig b u) q = (traceWith e sig b t).cpu.GPR[0].toNat) :
    let s := traceWith e sig b
    ∃ d, h < d ∧ d ≤ t ∧ field (s d) q 696 = field (s h) i lm.procPidOff ∧
      ∀ r, d ≤ r → r ≤ u → Transport.live lm (s r) q ∧
        pidOf (s r) q = (s t).cpu.GPR[0].toNat := by
  let s := traceWith e sig b
  have physical := ProcessBoundary.family.work.physical
  have sim := ProcessBoundary.replay (sig := sig) boot
  have endUser : ProcessView.User (Kernel.Spec.Execution.traceWith e sig b) u q := by
    unfold ProcessView.User
    rw [sim.state (sim.covered.mpr cov)]
    exact user
  have live : Transport.live lm (s u) q :=
    .inl (ProcessBoundary.visit boot (sim.covered.mpr cov) endUser).2.user.runnable
  have hist := (physical.user boot cov user.1).pid.history
  obtain ⟨p,f,d,fd,du,_,entered,rax,_,kernel,free,ppid,_,kept⟩ := hist.origin q live large
  have fu : f < u := Nat.lt_of_le_of_lt fd du
  have numF : (regRax (s f).cpu).toNat = 22 := by rw [rax]; rfl
  obtain ⟨v,appF,pubF,countF⟩ := forkCounterCut boot cov entered numF fu user.1
  obtain ⟨dv,posF,pidF⟩ := pubF q d fd kernel free (kept (d+1) (by omega) du).1
  have vu : v < u := by
    apply Nat.lt_of_not_ge
    intro le
    have zero := appF.kernel u fu le
    rw [user.1] at zero
    contradiction
  have idF : pidOf (s u) q = pidCounter (s f) :=
    (kept v dv (Nat.le_of_lt vu)).2.symm.trans (pidF.trans (countF posF).1)
  have ht := app.order
  obtain ⟨t',app',pubH,countH⟩ := forkCounterCut boot cov fork num (by omega) user.1
  obtain rfl := ProcessFiles.unique app app'
  have hf : h = f := by
    rcases Nat.lt_trichotomy h f with earlier | eq | later
    · obtain ⟨r,appR,_,born⟩ := forkCounterCut boot (cov.mono (Nat.le_of_lt fu)) fork num
        earlier entered.1
      obtain rfl := ProcessFiles.unique app appR
      obtain ⟨_,c,m,hm,mf,there,id⟩ := born positive
      have below := (physical.user boot (cov.mono (Nat.le_of_lt fu)) entered.1).pid.history.past
        m mf ⟨h,Nat.le_of_lt hm,fork.1⟩ c there
      exact (Nat.ne_of_lt below (id.trans (same.symm.trans idF))).elim
    · exact eq
    have dh : d < h := by
      apply Nat.lt_of_not_ge
      intro ge
      have zero := kernel h later (by omega)
      rw [fork.1] at zero
      contradiction
    have atH := kept h dh (by omega)
    have below := (physical.user boot (cov.mono (by omega : h ≤ u)) fork.1).pid.history.bound q atH.1
    exact (Nat.ne_of_lt below (atH.2.trans (same.trans (countH positive).1))).elim
  subst f
  have pi : p = i := Option.some.inj (entered.2.1.symm.trans fork.2.1)
  subst p
  obtain ⟨dt,_,_⟩ := pubH q d fd kernel free (kept (d+1) (by omega) du).1
  refine ⟨d+1,by omega,dt,ppid,?_⟩
  intro r lo hi
  exact ⟨(kept r lo hi).1,(kept r lo hi).2.trans same⟩

end Kernel.Proofs.Direct.ProcessSwitch
