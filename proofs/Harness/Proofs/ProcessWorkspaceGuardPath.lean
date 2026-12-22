import Harness.Proofs.ProcessWorkspaceGuardSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1500000
set_option maxRecDepth 16384

namespace Harness.Proofs.ProcessWorkspace.Guard
open Harness.Spec.Runtime Harness.Spec.Headline
open JobChannel.HTTPS.Agent JobChannel.Harness
open JobChannel.HTTPS.Agent.ToolsShared (CPU)
open Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView (User Next Away Call)
open JobChannel.Startup
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ProcessTools (Active OffGate RunCondition Follows)

structure Walk (r : KernelRun) (k n u : Nat) : Prop where
  kernel : Kernel
  cov : r.Covered (k+n)
  view : ToolsView r k n
  follows : Follows r k n 1
  high : u ≤ k+n
  target : User r.state u 1

structure Here (r : KernelRun) (k n i : Nat) (f : Frame) (a : Tools.Action)
    (origin : CPU) (P : RunCondition) (j u : Nat)
    (es : List ResultIO.Event) (h : Nat) (s : CPU) : Prop where
  start : j ≤ h
  bound : h ≤ u
  active : Active r h 1 s
  past : ProcessResults.Past r k h i f es
  accepted : ToolIO.Accepted r k h i f a
  history : History r k n i f a origin P j h

variable {r : KernelRun} {k n i j u h l : Nat} {f : Frame} {a : Tools.Action}
  {origin s t : CPU} {P : RunCondition} {es : List ResultIO.Event}

theorem Walk.next (w : Walk r k n u) (start : User r.state h 1) (lt : h < u) :
    ∃ l, l ≤ u ∧ Next r.state 1 h l := by
  suffices aux : ∀ b, h < b → b ≤ u → User r.state b 1 →
      ∃ l, l ≤ u ∧ Next r.state 1 h l from aux u lt (Nat.le_refl _) w.target
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro lo hi visit
    by_cases prior : ∃ c, h < c ∧ c < b ∧ User r.state c 1
    · obtain ⟨c,early,before,atC⟩ := prior
      exact ih c before early (Nat.le_trans (Nat.le_of_lt before) hi) atC
    have bound := Nat.le_trans hi w.high
    exact ⟨b,hi,start,lo,fun c x y z => prior ⟨c,x,y,z⟩,visit,
      (ProcessTools.tools_pid w.kernel (w.cov.mono bound) visit).trans
        (ProcessTools.tools_pid w.kernel (w.cov.mono (by omega)) start).symm⟩

theorem History.extend (hist : History r k n i f a origin P j h)
    (away : Away r.state 1 h l)
    (row : h < k+n → Call large r.state 1 h → Record r k n i f a origin P h) :
    History r k n i f a origin P j l := by
  intro b lo hi cut call
  rcases Nat.lt_trichotomy b h with before | eq | after
  · exact hist b lo before cut call
  · subst b
    exact row cut call
  · exact False.elim (away b after hi ⟨call.1,call.2.1⟩)

theorem Here.before (v : Here r k n i f a origin P j u es h s)
    (more : ¬ Inside r k n i f a origin P j u) (off : OffGate s)
    (row : h < k+n → Call large r.state 1 h → Record r k n i f a origin P h) : h < u := by
  rcases Nat.eq_or_lt_of_le v.bound with eq | lt
  · subst u
    exact False.elim (more ⟨es,s,v.active,off,v.past,v.accepted,
      History.extend (l := h+1) v.history (fun _ lo hi => by omega) row⟩)
  · exact lt

theorem Here.quiet (v : Here r k n i f a origin P j u es h s)
    (w : Walk r k n u) (miss : ¬ Call large r.state 1 h)
    (hi : l ≤ u) (edge : Next r.state 1 h l) (now : Active r l 1 t) :
    Here r k n i f a origin P j u es l t := by
  obtain ⟨_,hist,_⟩ := w.view.pipes
  have le := Nat.le_of_lt edge.order
  have same := ProcessTools.taken_same (ProcessTools.command_issues w.kernel w.cov hist)
    edge.start edge.away le (Nat.le_trans hi w.high) (fun call _ _ => miss call)
  exact ⟨Nat.le_trans v.start le,hi,now,v.past.quiet edge same miss,
    ProcessTools.accepted_later v.accepted le same,
    History.extend v.history edge.away (fun _ call => (miss call).elim)⟩

theorem Here.step (v : Here r k n i f a origin P j u es h s)
    (w : Walk r k n u) (more : ¬ Inside r k n i f a origin P j u)
    (off : OffGate s) (go : ToolsTrace.Step s t) :
    ∃ l, h ≤ l ∧ Here r k n i f a origin P j u es l t := by
  suffices all : ∀ d b, u-b = d → Here r k n i f a origin P j u es b s →
      ∃ l, b ≤ l ∧ Here r k n i f a origin P j u es l t from all _ _ rfl v
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro b left atB
    have step := fun lt => w.follows b atB.past.lo lt s t atB.active go
    have before := atB.before more off (fun lt call => ((step lt).1 call).elim)
    obtain ⟨miss,move⟩ := step (Nat.lt_of_lt_of_le before w.high)
    obtain ⟨c,hi,edge⟩ := w.next atB.active.user before
    have lt := edge.order
    rcases move c (Nat.le_trans hi w.high) edge with retry | done
    · obtain ⟨l,le,next⟩ := ih (u-c) (by omega) c rfl (atB.quiet w miss hi edge retry)
      exact ⟨l,by omega,next⟩
    exact ⟨c,Nat.le_of_lt lt,atB.quiet w miss hi edge done⟩

theorem Here.route (v : Here r k n i f a origin P j u es h s)
    (w : Walk r k n u) (more : ¬ Inside r k n i f a origin P j u)
    (path : ProcessTools.Path OffGate s t) :
    ∃ l, h ≤ l ∧ Here r k n i f a origin P j u es l t := by
  induction path generalizing h with
  | nil => exact ⟨h,Nat.le_refl _,v⟩
  | cons off go _ ih =>
    obtain ⟨b,le,atB⟩ := v.step w more off go
    obtain ⟨l,hi,atL⟩ := ih atB
    exact ⟨l,Nat.le_trans le hi,atL⟩

end Harness.Proofs.ProcessWorkspace.Guard
