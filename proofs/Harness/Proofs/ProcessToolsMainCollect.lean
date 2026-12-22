import Harness.Proofs.ProcessToolsMainPending
import Harness.Proofs.ProcessToolsMainTarget

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace JobChannel.HTTPS.Agent.ProcessTools.Main
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (Away Call Next User)
open Harness.Spec.Headline Harness.Spec.Runtime
open _root_.JobChannel.Harness
open ToolsShared (CPU)
open Harness.Proofs.ProcessWorkspace (Startup)
open Harness.Proofs.ProcessWorkRun (ChildCalls)

variable {r : KernelRun} {k n j l u i : Nat} {s : CPU} {P : RunCondition}
    {fs : List Frame} {f : Frame}

def PriorEntries (r : KernelRun) (k n i : Nat) : Prop :=
  ∀ d < i, ∀ f a, (ToolIO.frames r k n)[d]? = some f → Tools.prepare f = some a →
    Entered r k n d f a

theorem PriorEntries.zero : PriorEntries r k n 0 :=
  fun d lt => (Nat.not_lt_zero d lt).elim

theorem PriorEntries.done (prior : PriorEntries r k n i)
    (count : (ToolIO.frames r k n).length ≤ i+1) : Earlier r k n := by
  intro d f a seen prepared bound
  exact prior d (by omega) f a seen prepared

theorem PriorEntries.next (prior : PriorEntries r k n i)
    (current : ToolIO.Current r k j i f) (hi : j ≤ k+n)
    (reached : ∀ a, Tools.prepare f = some a → Entered r k n i f a) :
    PriorEntries r k n (i+1) := by
  intro d lt g a seen prepared
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl | earlier
  · have eq := Option.some.inj ((current_at_cut current hi).symm.trans seen)
    subst g
    exact reached a prepared
  exact prior d earlier g a seen prepared

def SetupAt (r : KernelRun) (k n j : Nat) : Prop :=
  (∀ h, j ≤ h → h < k+n → Call large r.state 1 h → ToolIO.FileNumber (r.state h) 1 →
    (ToolIO.frames r k (h-k)).length ≠ 0) → ChildCalls r k n → Startup r k n

theorem SetupAt.current (setup : SetupAt r k n j) (now : ToolIO.Current r k j i f) :
    ChildCalls r k n → Startup r k n := by
  apply setup
  intro h lo _ _ _ zero
  have le := (frames_mono r k (show j-k ≤ h-k by omega)).length_le
  rw [now.1,zero] at le
  exact Nat.not_succ_le_zero i le

theorem SetupAt.next (setup : SetupAt r k n j) (next : Next r.state 1 j l)
    (absent : Call large r.state 1 j → ¬ ToolIO.FileNumber (r.state j) 1) :
    SetupAt r k n l := by
  intro late
  apply setup
  intro h lo hi call file
  rcases Nat.eq_or_lt_of_le lo with rfl | lt
  · exact (absent call file).elim
  rcases Nat.lt_or_ge h l with before | after
  · exact (next.away h lt before ⟨call.1,call.2.1⟩).elim
  exact late h after hi call file

theorem SetupAt.final (setup : SetupAt r k n j) (away : Away r.state 1 j (k+n))
    (absent : Call large r.state 1 j → ¬ ToolIO.FileNumber (r.state j) 1) :
    ChildCalls r k n → Startup r k n := by
  apply setup
  intro h lo hi call file
  rcases Nat.eq_or_lt_of_le lo with rfl | lt
  · exact (absent call file).elim
  exact (away h lt hi ⟨call.1,call.2.1⟩).elim

theorem Target.atCut (visit : CommandVisit r k u) (eq : u = k+n) : Target P r k n u :=
  ⟨visit,fun hi => (Nat.ne_of_lt hi eq).elim,fun hi => (Nat.ne_of_lt hi eq).elim⟩

theorem InputFlow.collect (flow : InputFlow r k j fs s) (kernel : Kernel)
    (first : FirstUser r.state k) (cov : r.Covered (k+n))
    (pv : ToolsView r k n)
    (motion : Follows r k n 1) (lo : k ≤ j) (le : j ≤ u) (hi : u ≤ k+n)
    (target : User r.state u 1) (ok : ∀ g ∈ fs, g.ok .command)
    (setup : SetupAt r k n j) (prior : PriorEntries r k n fs.length)
    (count : (ToolIO.frames r k (j-k)).length ≤ fs.length+1) :
    Target P r k n u ∨ ∃ l t f, j ≤ l ∧ l ≤ u ∧
      Active r l 1 t ∧ Channels r k l ∧ Complete r k l fs t f ∧
      (ChildCalls r k n → Startup r k n) := by
  obtain ⟨who,hist,_⟩ := pv.pipes
  have owns := command_issues kernel cov hist
  generalize dist : u-j = fuel
  induction fuel using Nat.strongRecOn generalizing j s with
  | ind d ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_trans le hi) with step | cut
    · by_cases arrived : ∃ f, Complete r k j fs s f
      · obtain ⟨f,ready⟩ := arrived
        exact .inr ⟨j,s,f,Nat.le_refl _,le,flow.active,flow.prior,ready,setup.current ready.past.current⟩
      obtain ⟨here,more⟩ :=
        (flow.step kernel first cov pv motion ok lo step).resolve_left arrived
      have absent : Call large r.state 1 j → ¬ ToolIO.FileNumber (r.state j) 1 :=
        fun call => (here call).2.2
      rcases Nat.eq_or_lt_of_le le with same | lt
      · subst u
        refine .inl ⟨flow.visit,?_,?_⟩
        · intro _ call
          obtain ⟨parent,num,noFile⟩ := here call
          have allowed : ∀ x ∈ ([0,25] : List Nat), x ∈ [0,1,25] := by decide
          exact Observed.main parent (allowed _ num) noFile
        intro _ away
        have limit := flow.bound owns hist motion away lo step (Nat.le_of_lt step)
          (Nat.le_refl _) ok count arrived
        rw [Nat.add_sub_cancel_left] at limit
        exact ⟨setup.final away absent,prior.done limit⟩
      obtain ⟨l,upper,next⟩ := nextTo kernel cov hi flow.active.user lt target
      have later := next.order
      have top := Nat.le_trans upper hi
      obtain ⟨v,follow⟩ := more l top next
      have bound := flow.bound owns hist motion next.away lo step (Nat.le_of_lt later)
        top ok count arrived
      have back := ih (u-l) (by omega) follow (by omega) upper (setup.next next absent) bound rfl
      rcases back with stop | ⟨m,t,f,lower,rest⟩
      · exact .inl stop
      exact .inr ⟨m,t,f,Nat.le_trans (Nat.le_of_lt later) lower,rest⟩
    · have eq : u = k+n := by omega
      have eq' : j = u := by omega
      have view : CommandVisit r k u := eq' ▸ flow.visit
      exact .inl (Target.atCut view eq)

end JobChannel.HTTPS.Agent.ProcessTools.Main
