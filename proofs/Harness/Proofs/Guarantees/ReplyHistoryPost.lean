import Harness.Proofs.Guarantees.ReplyHistoryCause
import Harness.Proofs.Guarantees.ReplyHistoryLocated
import Harness.Proofs.PipeTransferJournal

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ReplyHistory

open Kernel.Spec.Machine
open Harness.Spec.Headline Harness.Spec.ServiceSlot
open JobChannel (Bytes)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open Http.Cpu (PositiveReads AllBlocksUsed)

attribute [local irreducible] Harness.Spec.Runtime.Run.state

def LastRead (r : KernelRun) (i j : Nat) (pass : Bool) : Prop :=
  ∃ a b mask c, i ≤ a ∧ c < j ∧ CheckedRead r a b mask c ∧ Quiet r (c+1) j ∧
    if pass then 0 < (dword (r.state (c+1)).cpu 0).toInt
    else (dword (r.state (c+1)).cpu 0).toInt ≤ 0

structure PostOutcome (r : KernelRun) (x : TlsExchange) (d : Nat) (raw : Bytes) : Prop where
  order : x.tick ≤ d
  post : serviceArrival r d ServiceSite.postResume = true
  single : ∀ j, x.tick ≤ j → j < d → serviceArrival r j ServiceSite.post = false
  valid : PositiveReads x.reads.reverse
  success : raw ≠ [] →
    dword (r.state (d+1)).cpu 0 ≠ 0 ∧ raw = Http.response x.reads.reverse ∧
    AllBlocksUsed x.reads.reverse ∧ LastRead r x.tick d true
  failure : raw = [] → dword (r.state (d+1)).cpu 0 = 0 ∧
    (Http.response x.reads.reverse = [] ∨ LastRead r x.tick d false)

variable {r : KernelRun} {k n i j l d e f turn : Nat}
  {prior q requests out raw : Bytes} {groups : List (List Bytes)}
  {check : RoomCheck} {h : History.State} {x : TlsExchange}

theorem Located.ordered (trace : Located check r k n turn prior h requests groups out) :
    Ordered r k n prior h requests groups out := by
  induction trace with
  | pending => exact .pending
  | unavailable sent => exact .unavailable sent
  | error admission sizes cause sent =>
    refine Ordered.error admission sizes ?_ sent
    rcases cause with clock | empty | ⟨failed,_⟩
    · exact .inl clock
    · exact .inr (.inl empty)
    · exact .inr (.inr failed)
  | writing reply _ sent => exact .writing reply sent
  | complete reply _ _ ih => exact .complete reply ih

theorem LocatedHistories.ordered (trace : LocatedHistories check) : Histories := by
  intro run ed pin t cov lib
  exact Located.ordered (trace run ed pin t cov lib)

theorem sent_between (before : i ≤ j) (after : j ≤ l)
    (start : Pipes.sent r k i .reply = prior) (stop : Pipes.sent r k l .reply = prior) :
    Pipes.sent r k j .reply = prior := by
  have left := (Pipes.longer before r k .reply).1
  have right := (Pipes.longer after r k .reply).1
  rw [start] at left
  rw [stop] at right
  obtain ⟨xs,hx⟩ := left
  obtain ⟨ys,hy⟩ := right
  have back := congrArg List.length hy
  rw [← hx,List.length_append,List.length_append] at back
  have empty : xs = [] := List.length_eq_zero_iff.mp (by omega)
  rw [← hx,empty,List.append_nil]

theorem PostOutcome.passed (post : PostOutcome r x d raw)
    (started : k < x.tick) (nonempty : raw ≠ [])
    (later : d < e) (hi : e < k+n)
    (head : serviceArrival r e CodePort.replyHead.site = true)
    (quiet : Quiet r d e)
    (start : Pipes.sent r k (x.tick-k) .reply = prior)
    (stop : Pipes.sent r k (e+1-k) .reply = prior) :
    readClockPassed r k n prior := by
  obtain ⟨ok,_,_,a,b,mask,c,lo,lt,checked,silence,pos⟩ := post.success nonempty
  have early := checked.before
  have test := checked.tested
  have ret := checked.returned
  exact checked.passed (by omega) pos lt later hi post.post ok head
    (silence.join quiet) (sent_between (by omega) (by omega) start stop) stop

theorem PostOutcome.refusal (post : PostOutcome r x d [])
    (started : k < x.tick) (test : d < f) (writer : f < e) (hi : e < k+n)
    (branch : (r.state f).cpu.RIP = pcAt ServiceSite.postBranch)
    (failed : serviceArrival r f ServiceSite.postFailure = true)
    (call : (r.state e).cpu.RIP = pcAt ServiceSite.postFailure)
    (error : serviceArrival r e ServiceSite.unavailable = true)
    (quiet : Quiet r d e)
    (start : Pipes.sent r k (x.tick-k) .reply = prior)
    (stop : Pipes.sent r k (e+1-k) .reply = prior) :
    Rejection check r k n turn prior h q x.reads.reverse := by
  obtain ⟨zero,empty | ⟨a,b,mask,c,lo,lt,checked,silence,bad⟩⟩ := post.failure rfl
  · exact .inr (.inl empty)
  have early := checked.before
  have time := checked.tested
  have ret := checked.returned
  exact .inl (checked.rejected (by omega) bad lt test writer hi post.post zero branch
    failed call error (silence.join quiet) (sent_between (by omega) (by omega) start stop) stop)

end Harness.Proofs.ReplyHistory
