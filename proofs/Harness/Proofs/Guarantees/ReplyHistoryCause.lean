import Harness.Proofs.Guarantees.ReplyHistoryClock

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ReplyHistory

open Kernel.Spec.Machine
open Harness.Spec.Headline Harness.Spec.ServiceSlot Harness.Spec.ServiceSecurity
open JobChannel (Bytes)
open JobChannel.HTTPS.Agent
open scoped JobChannel.Startup.Virtual

attribute [local irreducible] Harness.Spec.Runtime.Run.state
variable {r : KernelRun} {k n i j l a b mask c d f e : Nat} {prior : Bytes}

theorem Quiet.join (left : Quiet r i j) (right : Quiet r j l) : Quiet r i l := by
  intro u lo hi
  rcases Nat.lt_or_ge u j with before | after
  · exact left u lo before
  · exact right u after hi

theorem Quiet.step
    (miss : (r.state (i+1)).cpu.RIP ≠ pcAt ServiceSite.readResume)
    (skip : (r.state (i+1)).cpu.RIP ≠ pcAt ServiceSite.post) : Quiet r i (i+1) := by
  intro u lo hi
  have eq : u = i := by omega
  subst u
  exact ⟨Bool.eq_false_iff.mpr fun h => miss (ServiceObservable.arrival_iff.mp h).2.2,
    Bool.eq_false_iff.mpr fun h => skip (ServiceObservable.arrival_iff.mp h).2.2⟩

theorem CheckedRead.positive (h : CheckedRead r a b mask c)
    (ok : 0 < (dword (r.state (c+1)).cpu 0).toInt) :
    timely r b = true ∧ dword (r.state (c+1)).cpu 0 = dword (r.state (a+1)).cpu 0 := by
  rw [h.copy,h.result] at ok ⊢
  cases time : timely r b with
  | false =>
    rw [time] at ok
    exact False.elim ((by decide : ¬ 0 < (0xffffffff : BitVec 32).toInt) ok)
  | true => exact ⟨rfl,rfl⟩

theorem CheckedRead.negative (h : CheckedRead r a b mask c)
    (bad : (dword (r.state (c+1)).cpu 0).toInt ≤ 0) :
    (∃ reason : ReadClockFailure, reason.observed (slotCpu r (b+1))) ∧
      (dword (r.state (mask+1)).cpu 3).toInt = -1 ∧
      (dword (r.state (c+1)).cpu 0).toInt = -1 := by
  rw [h.copy,h.result] at bad ⊢
  cases time : timely r b with
  | false =>
    have failed : (0xffffffff : BitVec 32).toInt = -1 := by decide
    exact ⟨(ServiceObservable.readClockFailure_iff _).mpr time,failed,failed⟩
  | true =>
    rw [time] at bad
    exact False.elim (Int.not_le_of_gt h.count.1 bad)

theorem CheckedRead.passed (h : CheckedRead r a b mask c)
    (lo : k ≤ a) (ok : 0 < (dword (r.state (c+1)).cpu 0).toInt)
    (later : c < d) (writer : d < e) (hi : e < k+n)
    (post : serviceArrival r d ServiceSite.postResume = true)
    (accepted : dword (r.state (d+1)).cpu 0 ≠ 0)
    (head : serviceArrival r e CodePort.replyHead.site = true)
    (quiet : Quiet r (c+1) e)
    (start : Pipes.sent r k (a+1-k) .reply = prior)
    (stop : Pipes.sent r k (e+1-k) .reply = prior) :
    readClockPassed r k n prior := by
  obtain ⟨time,same⟩ := h.positive ok
  exact ⟨a,b,c,d,e,lo,h.before,Nat.lt_trans h.tested h.returned,later,writer,hi,
    h.read,h.count,h.clock,time,h.take,same,post,accepted,head,h.quiet.join quiet,start,stop⟩

theorem CheckedRead.rejected (h : CheckedRead r a b mask c)
    (lo : k ≤ a) (bad : (dword (r.state (c+1)).cpu 0).toInt ≤ 0)
    (later : c < d) (test : d < f) (writer : f < e) (hi : e < k+n)
    (post : serviceArrival r d ServiceSite.postResume = true)
    (zero : dword (r.state (d+1)).cpu 0 = 0)
    (branch : (r.state f).cpu.RIP = pcAt ServiceSite.postBranch)
    (failed : serviceArrival r f ServiceSite.postFailure = true)
    (call : (r.state e).cpu.RIP = pcAt ServiceSite.postFailure)
    (error : serviceArrival r e ServiceSite.unavailable = true)
    (quiet : Quiet r (c+1) e)
    (start : Pipes.sent r k (a+1-k) .reply = prior)
    (stop : Pipes.sent r k (e+1-k) .reply = prior) :
    ∃ reason, readClockRejected r k n prior reason := by
  obtain ⟨⟨reason,time⟩,exit,take⟩ := h.negative bad
  exact ⟨reason,a,b,mask,c,d,f,e,lo,h.before,h.tested,h.returned,later,test,writer,hi,
    h.read,h.count,h.clock,time,h.apply,h.exit,exit,h.take,take,post,zero,branch,failed,
    call,error,h.quiet.join quiet,start,stop⟩

end Harness.Proofs.ReplyHistory
