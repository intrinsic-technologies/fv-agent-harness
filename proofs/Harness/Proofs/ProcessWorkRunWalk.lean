import Harness.Proofs.ProcessWorkRunSafe
import Harness.Proofs.ProcessWorkVisitsResume
import Harness.Proofs.ProcessToolsVisits

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

namespace Harness.Proofs.ProcessWorkRun
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ProcessResults
open JobChannel.Harness Harness.Spec.Runtime Harness.Spec.Headline
open Kernel.Spec.Guarantees
open ProcessView (Call Next User nr Attribution)
open ToolsShared
open ProcessTools (Active Issued OffGate)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

attribute [local irreducible] Harness.Spec.Runtime.Run.state

structure Walk (r : KernelRun) (k n h : Nat) : Prop where
  kernel : Kernel
  cov : r.Covered (k+n)
  pv : ToolsView r k n
  follow : ProcessTools.Follows r k n 1
  owns : ∃ who : Attribution, ProcessTools.CommandIssues r k n who
  high : h < k+n
  target : Call large r.state 1 h

structure Here (r : KernelRun) (k h i : Nat) (f : Frame)
    (es : List ResultIO.Event) (j : Nat) (s : CPU) : Prop where
  past : Past r k j i f es
  active : Active r j 1 s
  le : j ≤ h

variable {r : KernelRun} {k n i j h l pc : Nat} {f : Frame} {s t u : CPU}
  {es : List ResultIO.Event}

theorem Walk.next (w : Walk r k n h) (user : User r.state j 1) (lt : j < h) :
    ∃ l, l ≤ h ∧ Next r.state 1 j l := by
  suffices someVisit : ∀ b, j < b → b ≤ h → User r.state b 1 →
      ∃ l, l ≤ h ∧ Next r.state 1 j l from
    someVisit h lt (Nat.le_refl _) ⟨w.target.1,w.target.2.1⟩
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro lo hi there
    by_cases prior : ∃ c, j < c ∧ c < b ∧ User r.state c 1
    · obtain ⟨c,lc,bc,seen⟩ := prior
      exact ih c bc lc (by omega) seen
    have := w.high
    exact ⟨b,hi,user,lo,fun c lc bc seen => prior ⟨c,lc,bc,seen⟩,there,
      (ProcessTools.tools_pid w.kernel (w.cov.mono (by omega)) there).trans
        (ProcessTools.tools_pid w.kernel (w.cov.mono (by omega)) user).symm⟩

theorem Here.quiet (now : Here r k h i f es j s) (w : Walk r k n h)
    (miss : ¬ Call large r.state 1 j) (le : l ≤ h) (next : Next r.state 1 j l)
    (later : Active r l 1 t) : Here r k h i f es l t := by
  obtain ⟨_,owns⟩ := w.owns
  have same := ProcessTools.taken_same owns next.start next.away (Nat.le_of_lt next.order)
    (Nat.le_trans le (Nat.le_of_lt w.high)) (fun call _ _ => miss call)
  exact ⟨now.past.quiet next same miss,later,le⟩

theorem Here.before (now : Here r k h i f es j s) (w : Walk r k n h)
    (miss : ¬ Call large r.state 1 j) : j < h :=
  Nat.lt_of_le_of_ne now.le (fun eq => miss (eq.symm ▸ w.target))

theorem Here.route (now : Here r k h i f es j s) (w : Walk r k n h) (path : Guard s t) :
    ∃ l, j ≤ l ∧ Here r k h i f es l t := by
  suffices go : ∀ d b u, h-b = d → Here r k h i f es b u → Guard u t →
      ∃ l, b ≤ l ∧ Here r k h i f es l t from go _ _ _ rfl now path
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro b u diff here p
    cases p with
    | nil => exact ⟨b,Nat.le_refl _,here⟩
    | cons off step tail =>
      have miss := (w.follow b here.past.lo (Nat.lt_of_le_of_lt here.le w.high)
        _ _ here.active step).1
      obtain ⟨c,le,next⟩ := w.next here.active.user (here.before w miss)
      obtain ⟨_,owns⟩ := w.owns
      obtain ⟨_,v,active,rest⟩ := ProcessTools.Path.advance w.follow owns here.past.lo
        (Nat.le_trans le (Nat.le_of_lt w.high)) next here.active step off tail
      have lt := next.order
      obtain ⟨l,above,done⟩ := ih (h-c) (by omega) c v rfl (here.quiet w miss le next active) rest
      exact ⟨l,by omega,done⟩

theorem Here.issue (now : Here r k h i f es j s) (w : Walk r k n h) (req : Request s pc) :
    ∃ l, j ≤ l ∧ Here r k h i f es l s ∧ Issued r 1 l s := by
  suffices go : ∀ d b, h-b = d → Here r k h i f es b s →
      ∃ l, b ≤ l ∧ Here r k h i f es l s ∧ Issued r 1 l s from go _ _ rfl now
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro b diff here
    rcases ProcessWorkspace.Visits.issue w.kernel w.cov w.pv here.past.lo
        (Nat.lt_of_le_of_lt here.le w.high) here.active req with ⟨miss,retry⟩ | issue
    · obtain ⟨c,le,next⟩ := w.next here.active.user (here.before w miss)
      have active := retry c (Nat.le_trans le (Nat.le_of_lt w.high)) next
      have lt := next.order
      obtain ⟨l,above,done⟩ := ih (h-c) (by omega) c rfl (here.quiet w miss le next active)
      exact ⟨l,by omega,done⟩
    exact ⟨b,Nat.le_refl _,here,issue⟩

theorem Here.resume (now : Here r k h i f es j s) (w : Walk r k n h)
    (req : Request s pc) (issue : Issued r 1 j s) (next : Next r.state 1 j l)
    (le : l ≤ h)
    (other : nr r.state j = 0 →
      ¬ ProcessView.Endpoint r.state 1 j (Pipes.index JobChannel.Harness.Pipe.command) false) :
    ∃ t, Resume r k n ⟨j,l⟩ s t pc ∧ Here r k h i f (es ++ [⟨j,l⟩]) l t := by
  obtain ⟨_,owns⟩ := w.owns
  have hi := Nat.le_trans le (Nat.le_of_lt w.high)
  have same := ProcessTools.taken_same owns next.start next.away (Nat.le_of_lt next.order) hi
    (by
      intro _ endpoint numbers
      rcases numbers with first | second
      · exact other first endpoint
      have two : (JobChannel.Gate.gpr s 0).toNat = 2 := by
        rw [← now.active.toSample.rax]; exact second
      have allowed := req.number
      rw [two] at allowed
      exact (by decide : 2 ∉ ([0,1,4,5,8,10,11,15,22,24,27,30] : List Nat)) allowed)
  obtain ⟨reply,after⟩ := ProcessWorkspace.Visits.returned w.kernel w.cov w.pv
    now.past.lo hi now.active.toSample req issue next
  exact ⟨_,reply,now.past.call next same issue.call,after,le⟩

end Harness.Proofs.ProcessWorkRun
