import Harness.Proofs.ProcessWorkRunWaited
import Harness.Proofs.ProcessWorkRunBody
import Harness.Proofs.ProcessWorkRunChildSpec
import Harness.Proofs.ProcessToolsAccepted
import Harness.Proofs.ProcessDisclosureOrigin
import Kernel.Proofs.ChildStatusOrderSpec
import Harness.Proofs.ProcessPinned

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1700000
namespace Harness.Proofs.ProcessWorkRun
open JobChannel.HTTPS.Agent JobChannel.Harness Harness.Spec.Runtime Harness.Spec.Headline
open Kernel.Spec.Guarantees
open ProcessView (Attribution Call User nr pid Away)
open Kernel.Proofs.Direct (pin pin_eq_pinned)
open Kernel.Proofs.Direct.ChildStatus (WaitOrder)
open Harness.Proofs.ProcessDisclosure
open ProcessResults.Run (PartialPump PartialWait)
open ProcessTools (RunProof)
variable {r : KernelRun} {k n j h b l : Nat} {p : Fin 16} {w : ResultIO.Event}

theorem Waited.excludes (order : WaitOrder) (cov : r.Covered h)
    (parent : Capture.ChildOrigin r k h p 1 j b) (largeSlot : 3 ≤ p.val)
    (child : User r.state h p) (done : Waited r b l w) (le : l ≤ h) : False := by
  have boot : Booted pin r.world r.env r.initial := by rw [pin_eq_pinned]; exact r.boot
  obtain ⟨_,lt,issue,num,pub,pos,id,_,stay⟩ := parent
  have same := (stay b (Nat.le_refl _) (Nat.le_of_lt lt)).2
  have atFork : Call pin r.state 1 j := by rw [pin_eq_pinned]; exact issue
  have atWait : Call pin r.state 1 w.issue := by rw [pin_eq_pinned]; exact done.call
  have number : nr r.state j = 22 := by rw [nr,num]; rfl
  have childPid : (ProcessView.pid r.state h p).toNat = (r.state b).cpu.GPR[0].toNat := by
    rw [← same,id]
  exact order (sig := r.signals) boot cov atFork number pub pos lt largeSlot child
    childPid done.after atWait done.number done.opts done.pid done.next (Nat.le_trans done.high le)

theorem constantStream (owns : ∃ who : Attribution, ProcessTools.CommandIssues r k n who)
    (low : j ≤ h) (high : h ≤ k+n) (start : User r.state j 1)
    (noRead : ∀ u, j ≤ u → u < h → Call large r.state 1 u → ¬ CommandRead r u) :
    Pipes.taken r k (h-k) .command = Pipes.taken r k (j-k) .command := by
  obtain ⟨who,issues⟩ := owns
  suffices all : ∀ d a b, b-a = d → j ≤ a → a ≤ b → b ≤ h → User r.state a 1 →
      Pipes.taken r k (b-k) .command = Pipes.taken r k (a-k) .command from
    all _ _ _ rfl (Nat.le_refl _) low (Nat.le_refl _) start
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro a b len left le right user
    by_cases middle : ∃ c, a < c ∧ c < b ∧ User r.state c 1
    · obtain ⟨c,ac,cb,visit⟩ := middle
      exact (ih (b-c) (by omega) c b rfl (by omega) (by omega) right visit).trans
        (ih (c-a) (by omega) a c rfl left (by omega) (by omega) user)
    have away : Away r.state 1 a b := fun c ac cb visit => middle ⟨c,ac,cb,visit⟩
    rcases Nat.eq_or_lt_of_le le with eq | lt
    · rw [eq]
    exact ProcessTools.taken_same issues user away le (Nat.le_trans right high)
      (fun call endpt num => noRead a left (Nat.lt_of_lt_of_le lt right) call ⟨endpt,num⟩)

theorem childStream (kernel : Kernel) (cov : r.Covered (k+n))
    (pv : ToolsView r k n)
    (follow : ProcessTools.Follows r k n 1)
    (owns : ∃ who : Attribution, ProcessTools.CommandIssues r k n who)
    (user : FirstUser r.state k) (files : ProcessView.Files.History large r.state k (k+n))
    (retained : Capture.PendingRetention r k n) (drain : PartialPump r k n)
    (wait : PartialWait r k n) (order : WaitOrder) (proof : RunProof Observed r k n)
    (parent : Capture.ChildOrigin r k h p 1 j b) (largeSlot : 3 ≤ p.val)
    (child : User r.state h p) (high : h ≤ k+n) :
    Pipes.taken r k (h-k) .command = Pipes.taken r k (j-k) .command := by
  have origin := parent
  obtain ⟨lo,lt,call,num,pub,pos,_⟩ := origin
  have before := Nat.lt_trans pub.order lt
  have number : nr r.state j = 22 := by rw [nr,num]; rfl
  obtain ⟨i,f,a,s,es,t,record⟩ := proof j lo (Nat.lt_of_lt_of_le before high) call
    (.inl (by rw [number]; decide))
  obtain ⟨first,rfl,frame⟩ := record.facts.fork number
  apply constantStream owns (Nat.le_of_lt before) high record.active.user
  intro u le upper target later
  have earlier : j < u := by
    apply Nat.lt_of_le_of_ne le
    intro eq
    subst u
    have which := later.2
    omega
  have walk : Walk r k n u := ⟨kernel,cov,pv,follow,owns,Nat.lt_of_lt_of_le upper high,target⟩
  obtain ⟨w,done⟩ := walk.waited later user retained files drain wait record.run record.entry
    ⟨record.past,record.active,le⟩ frame record.issue earlier pub pos
  exact done.excludes order (cov.mono high) parent largeSlot child (Nat.le_of_lt upper)

theorem childCalls (kernel : Kernel) (cov : r.Covered (k+n))
    (pv : ToolsView r k n)
    (follow : ProcessTools.Follows r k n 1)
    (owns : ∃ who : Attribution, ProcessTools.CommandIssues r k n who)
    (user : FirstUser r.state k) (files : ProcessView.Files.History large r.state k (k+n))
    (retained : Capture.PendingRetention r k n) (drain : PartialPump r k n)
    (wait : PartialWait r k n) (order : WaitOrder) (proof : RunProof Observed r k n)
    (origins : Capture.ToolOrigins r k n) : ChildCalls r k n := by
  intro h p member other
  obtain ⟨lo,hi,issue,image,_⟩ := ProcessToolFiles.mem_fileCalls.mp member
  have under := Nat.le_of_lt hi
  have child : User r.state h p := ⟨issue.1,issue.2.1⟩
  have big := (Or.resolve_left image other).1
  obtain ⟨j,b,origin⟩ := origins h p lo under big child image
  have same := childStream kernel cov pv follow owns user files retained drain wait
    order proof origin big child under
  obtain ⟨low,before,issued,number,pub,_⟩ := origin
  have earlier := Nat.lt_trans pub.order before
  obtain ⟨i,f,a,s,es,t,record⟩ := proof j low (Nat.lt_trans earlier hi) issued
    (.inl (by rw [nr,number]; decide))
  exact ⟨i,f,a,ProcessTools.accepted_later record.accepted (Nat.le_of_lt earlier) same,record.run⟩

open ProcessWorkspace (AfterStart ForPrefix)

theorem childCallsForPrefix {forms : ProcessTools.Forms} (kernel : Kernel)
    (view : AfterStart ToolsView)
    (sim : ProcessSlotTransport.SlotTransportFor forms) (sites : ProcessTools.SiteForms forms)
    (files : AfterStart fun r k n => ProcessView.Files.History large r.state k (k+n))
    (retained : Capture.AtCuts Capture.PendingRetention) (drain : Capture.AtCuts PartialPump)
    (wait : Capture.AtCuts PartialWait) (order : WaitOrder)
    (proof : ForPrefix (RunProof Observed)) (origins : Capture.AtCuts Capture.ToolOrigins) :
    ForPrefix ChildCalls := by
  intro r ed pin k n user cov prior two
  have pv := view r ed pin k n user cov
  obtain ⟨who,hist,_⟩ := pv.pipes
  intro j p member other
  exact childCalls kernel cov pv (ProcessTools.follows_pinned kernel cov pv sim sites)
    ⟨who,ProcessTools.command_issues kernel cov hist⟩ user (files r ed pin k n user cov)
    (fromCuts retained r ed pin k n user cov) (fromCuts drain r ed pin k n user cov)
    (fromCuts wait r ed pin k n user cov) order (proof r ed pin k n user cov prior two)
    (fromCuts origins r ed pin k n user cov) member other

end Harness.Proofs.ProcessWorkRun
