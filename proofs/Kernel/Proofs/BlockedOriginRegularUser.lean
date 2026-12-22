import Kernel.Proofs.BlockedOriginRegularScan
import Kernel.Proofs.ProcessPipeUnselectedRegular
import Kernel.Proofs.RestartUserFrames

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PipeRetry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open RunGuardCold ProcessSwitch ProcessPipeCall
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j l n : Nat} {v : Slot} {ip : Addr}

private theorem choiceFrames (restart : ProcessPipeVisit.RestartByUser) :
    ChoiceG (fun _ _ _ => True) := by
  intro w e sig b u ret k x v l facts choice run le inside cov user
  rcases restart facts choice run le inside cov user with
    ⟨d,y,kd,dl,wait,round,frames,_⟩ | ⟨_,frames⟩
  · have fresh := wait.parkFacts (fun _ h => nomatch h)
    refine .inr ⟨d,y,kd,Nat.le_of_lt dl,⟨none,0x2071d0,fresh,.inl (scanRound fresh round)⟩,
      trivial,?_⟩
    intro i blocked
    have live := (SlotModel.ProcessRun.Orphan.frame_live (c := y) (.refl _) i).mpr
      (.inr blocked.1)
    exact (frames i live).1
  exact .inl ⟨trivial,fun i blocked => (frames i blocked.1).1⟩

private theorem regularAnswer (one : RegularFreshWrite 1) (three : RegularFreshWrite 3)
    (entry : PhysicalEntry LiveQueueVisits w e sig b j v)
    (call : IssuedCall w e sig b j v n ip)
    (jl : j < l) (cov : CoveredPrefix e sig b l) (user : (traceWith e sig b l).cpu.CPL = 3)
    (bad : ¬ NoRegularWrite (traceWith e sig b) v j) :
    ∃ d y, j < d ∧ d ≤ l ∧ Approach w e sig b d y ∧ FreshG w e sig b v j y := by
  have sim := ProcessBoundary.replay (sig := sig) entry.here.boot
  have cover := sim.covered.mpr cov
  have atJ := sim.state (cover.mono (Nat.le_of_lt jl))
  obtain ⟨k,kl,start⟩ := RunIngress.firstUserUpTo _ l ⟨l,Nat.le_refl _,user⟩
  have first : FirstUser (Execution.traceWith e sig b) k := by
    refine ⟨?_,?_⟩
    · rw [sim.state (cover.mono kl)]
      exact start.1
    intro r lt
    rw [sim.state (cover.mono (by omega : r ≤ l))]
    exact start.2 r lt
  unfold NoRegularWrite at bad
  have mem : nr (traceWith e sig b) j ∈ [1,3] :=
    Classical.byContradiction fun no => bad fun h => (no h).elim
  have plans : RegularFreshWrite (nr (traceWith e sig b) j) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with eq | eq
    · rw [eq]
      exact one
    rw [eq]
    exact three
  have num : nr (Execution.traceWith e sig b) j = nr (traceWith e sig b) j := by
    unfold nr
    rw [atJ]
  have ready := plans entry call first cover jl num
  have answer := ready (by
    rw [atJ]
    exact Classical.byContradiction fun no => bad (fun _ => no))
  rcases answer with ⟨d,y,jd,dl,_,peers,_,_,done,_⟩ | ⟨no,_⟩
  · refine ⟨d,y,jd,dl,approachAnswer done,?_⟩
    simp only [FreshG]
    intro i blocked
    have ne : i ≠ v := by
      rintro rfl
      exact absurd (done.runnable.symm.trans blocked.1) (by decide)
    have fr := (peers i ne).1
    rw [atJ] at fr
    exact .inr ⟨ne,fr⟩
  rw [sim.state cover] at no
  exact (no user).elim

private theorem regularVisit (scalar : FreshBound (fun n => n < 2))
    (vector : FreshBound (fun n => n = 2 ∨ n = 3)) (others : OtherBound)
    (one : RegularFreshWrite 1) (three : RegularFreshWrite 3)
    (visit : KernelVisit w e sig b j v) (jl : j < l)
    (inside : BlockFrame.Interior (traceWith e sig b) j l)
    (cov : CoveredPrefix e sig b l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ d y, j < d ∧ d ≤ l ∧ Approach w e sig b d y ∧ FreshG w e sig b v j y := by
  have start : User (traceWith e sig b) j v :=
    ⟨visit.1.src.user.cpu.ready.slot.user.cpl,visit.1.src.user.cpu.ready.slot.active⟩
  have peer {i d y} (jd : j < d)
      (carry : Carried w e sig b i j (traceWith e sig b j) d y) : i ≠ v := by
    rintro rfl
    exact carry.away j (Nat.le_refl _) jd start
  have other (kind : 4 ≤ nr (traceWith e sig b) j ∨
      UserRun.AtTrap w sig (j+1) v (traceWith e sig b (j+1))) :
      ∃ d y, j < d ∧ d ≤ l ∧ Approach w e sig b d y ∧ FreshG w e sig b v j y := by
    obtain ⟨d,y,jd,dl,path,move⟩ := others visit kind jl inside (.user cov user)
    refine ⟨d,y,jd,dl,path,?_⟩
    simp only [FreshG]
    intro i blocked
    exact .inr ⟨peer jd (move i blocked),(move i blocked).words⟩
  rcases visit with ⟨entry,⟨n,ip,call⟩ | trap⟩
  · by_cases good : NoRegularWrite (traceWith e sig b) v j
    · have fresh (out : AtSource e sig b v j l ∨ ∃ d y, j < d ∧ d ≤ l ∧
          Approach w e sig b d y ∧ NewOrCarried w e sig b v j d y) :
          ∃ d y, j < d ∧ d ≤ l ∧ Approach w e sig b d y ∧ FreshG w e sig b v j y := by
        rcases out with event | ⟨d,y,jd,dl,path,move⟩
        · have sim := ProcessBoundary.replay (sig := sig) entry.here.boot
          have no := event.1
          rw [sim.state (sim.covered.mpr cov)] at no
          exact (no user).elim
        refine ⟨d,y,jd,dl,path,?_⟩
        simp only [FreshG]
        intro i blocked
        rcases move i blocked with ⟨eq,ip,sleeping⟩ | carry
        · subst i
          exact .inl ⟨rfl,ip,sleeping.saved,good⟩
        exact .inr ⟨peer jd carry,carry.words⟩
      rcases Nat.lt_or_ge (nr (traceWith e sig b) j) 2 with low | high
      · exact fresh (scalar entry call low jl inside (.user cov user))
      rcases Nat.lt_or_ge (nr (traceWith e sig b) j) 4 with low | high
      · exact fresh (vector entry call (by omega) jl inside (.user cov user))
      exact other (.inl high)
    exact regularAnswer one three entry call jl cov user good
  exact other (.inr trap)

theorem userHistoryG (scalar : FreshBound (fun n => n < 2))
    (vector : FreshBound (fun n => n = 2 ∨ n = 3)) (others : OtherBound)
    (restart : ProcessPipeVisit.RestartByUser)
    (one : RegularFreshWrite 1) (three : RegularFreshWrite 3) : UserHistoryG := by
  intro w e sig b l boot cov user
  induction l using Nat.strongRecOn with
  | ind l ih =>
    by_cases past : ∃ j < l, (traceWith e sig b j).cpu.CPL = 3
    · obtain ⟨j,jl,start,inside⟩ := previousUser _ past
      have old := ih j jl (cov.mono (Nat.le_of_lt jl)) start
      refine intervalFromUser boot cov start jl inside ?_ ?_
      · exact fun src path => old.user src path jl inside
      intro v visit
      obtain ⟨d,y,jd,dl,path,move⟩ := regularVisit scalar vector others one three
        visit jl inside cov user
      have pending := move.sleepers old ⟨start,visit.1.src.user.cpu.ready.slot.active⟩ jd
        (fun r lo hi => inside r lo (by omega))
      exact (scheduleWithoutRows (choiceFrames restart) cov user path pending dl
        (fun r lo hi => inside r (by omega) hi)).2
    have first := Sleepers.first boot ⟨user,fun j lt hit => past ⟨j,lt,hit⟩⟩
    simp only [SleepersG]
    intro i blocked
    obtain ⟨j,_,old⟩ := first i blocked
    exact (past ⟨j,old.before,old.saved.issue.origin.entered.1⟩).elim

end Kernel.Proofs.Direct.PipeRetry
