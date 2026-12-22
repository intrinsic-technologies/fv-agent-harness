import Kernel.Proofs.BlockedOriginAdvance
import Kernel.Proofs.BlockedOriginVisit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PipeRetry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open RunGuardCold ProcessSwitch
open SlotModel.Schedule (stateWord)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {k l : Nat}

def ChoiceByUser : Prop :=
  ∀ {w e sig b u ret k x v l}, ParkFacts w e sig b u ret false k x →
    ParkChoice v ret (view x) → stateWord x.cpu.external v = 1 →
    Sleepers w e sig b k x → k ≤ l →
    (∀ r, k ≤ r → r < l → (traceWith e sig b r).cpu.CPL ≠ 3) →
    CoveredPrefix e sig b l → (traceWith e sig b l).cpu.CPL = 3 →
    Sleepers w e sig b l (traceWith e sig b l) ∨
      ∃ d y, k < d ∧ d ≤ l ∧ Approach w e sig b d y ∧ Sleepers w e sig b d y

theorem approachByUser (retry : CallbackByUser) (pick : ChoiceByUser)
    (cov : CoveredPrefix e sig b l) (user : (traceWith e sig b l).cpu.CPL = 3)
    (start : Approach w e sig b k x) (old : Sleepers w e sig b k x)
    (le : k ≤ l) (inside : ∀ r, k ≤ r → r < l → (traceWith e sig b r).cpu.CPL ≠ 3) :
    Sleepers w e sig b l (traceWith e sig b l) := by
  suffices ∀ fuel : Nat, l < k + fuel → Sleepers w e sig b l (traceWith e sig b l) from
    this (l+1) (by omega)
  intro fuel
  induction fuel generalizing k x with
  | zero => intro bound; omega
  | succ fuel ih =>
    intro bound
    have later {d y} (kd : k < d) (dl : d ≤ l)
        (next : Approach w e sig b d y) (sleepers : Sleepers w e sig b d y) :
        Sleepers w e sig b l (traceWith e sig b l) :=
      ih next sleepers dl (fun r lo hi => inside r (by omega) hi) (by omega)
    have choose {d y u ret v} (kd : k ≤ d) (dl : d ≤ l)
        (facts : ParkFacts w e sig b u ret false d y)
        (run : stateWord y.cpu.external v = 1) (choice : ParkChoice v ret (view y))
        (pending : Sleepers w e sig b d y) : Sleepers w e sig b l (traceWith e sig b l) := by
      rcases pick facts choice run pending dl (fun r lo hi => inside r (by omega) hi) cov user with
        done | ⟨q,z,dq,ql,next,kept⟩
      · exact done
      exact later (by omega) ql next kept
    obtain ⟨u,ret,facts,path⟩ := start
    rcases path with scan | ⟨v,run,choice⟩
    · obtain ⟨d,y,kd,dl,ticks,stop,outside⟩ :=
        scan.byUser facts.actual facts.covered le user
      have pending := old.scan facts.boot facts.actual facts.covered ticks outside
      rcases stop with idle | ⟨idle,first,n,flag,entry,prev⟩ | ⟨v,after,run,choice⟩
      · have atIdle := idle.scan.parkFacts (fun v eq => (idle.sleeper (idle.active v eq)).2.2.1)
        exact later kd dl ⟨u,ret,atIdle,.inl (scanIdle idle)⟩ pending
      · obtain ⟨cost,pos,dispatch⟩ := entry.handlerCutTrace
        obtain ⟨t,a,dt,tl,_,_,_,h,cut⟩ := byUser dispatch
          (fun step => (parkDispatchScan step).root.1.1.1.priv.1)
          entry.facts.actual entry.facts.covered dl user
        obtain ⟨m,r,z,tr,rl,out,body⟩ := retry h pending prev cut tl cov user
        obtain ⟨_,len,advance⟩ := advanceCarries h pending prev cut out body
        obtain ⟨q,c,rq,ql,_,_,ready,next,sleepers⟩ := byUser advance
          (fun tick => (tick.checks (b := b) facts.boot.1).2.priv)
          out.facts.actual out.facts.covered rl user
        exact later (by omega) ql ⟨u,ret,ready,.inl next⟩ sleepers
      exact choose (Nat.le_of_lt kd) dl after run choice pending
    exact choose (Nat.le_refl _) le facts run choice old

theorem userHistoryOfGroups
    (scalar : FreshBound (fun n => n < 2))
    (vector : FreshBound (fun n => n = 2 ∨ n = 3))
    (others : OtherBound) (retry : CallbackByUser) (pick : ChoiceByUser) : UserHistory := by
  suffices visits : VisitHistory False by
    intro w e sig b d boot cov user
    exact visits.users boot cov user
  intro w e sig b j v d visit old jd inside obs final
  have user := final.elim id False.elim
  have bound : Bound e sig b d := .user obs.1 user
  have finish {l y} (jl : j < l) (ld : l ≤ d) (path : Approach w e sig b l y)
      (pending : Sleepers w e sig b l y) : Sleepers w e sig b d (traceWith e sig b d) :=
    approachByUser retry pick obs.1 user path pending ld
      fun r lo hi => inside r (by omega) hi
  have other (kind : 4 ≤ nr (traceWith e sig b) j ∨
      UserRun.AtTrap w sig (j+1) v (traceWith e sig b (j+1))) :
      Sleepers w e sig b d (traceWith e sig b d) := by
    obtain ⟨l,y,jl,ld,path,move⟩ := others visit kind jd inside bound
    exact finish jl ld path (old.carry move)
  rcases visit with ⟨entry,⟨n,ip,call⟩ | trap⟩
  · have fresh (out : AtSource e sig b v j d ∨ ∃ l y, j < l ∧ l ≤ d ∧
        Approach w e sig b l y ∧ NewOrCarried w e sig b v j l y) :
        Sleepers w e sig b d (traceWith e sig b d) := by
      rcases out with atSource | ⟨l,y,jl,ld,path,move⟩
      · have sim := ProcessBoundary.replay (sig := sig) entry.here.boot
        have no := atSource.1
        rw [sim.state (sim.covered.mpr obs.1)] at no
        exact (no user).elim
      exact finish jl ld path (move.sleepers old)
    rcases Nat.lt_or_ge (nr (traceWith e sig b) j) 2 with low | high
    · exact fresh (scalar entry call low jd inside bound)
    rcases Nat.lt_or_ge (nr (traceWith e sig b) j) 4 with low | high
    · exact fresh (vector entry call (by omega) jd inside bound)
    exact other (.inl high)
  exact other (.inr trap)

end Kernel.Proofs.Direct.PipeRetry
