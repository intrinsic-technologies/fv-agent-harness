import Harness.Proofs.Guarantees.ReplyHistoryCaller
import Harness.Proofs.Guarantees.ReplyHistoryGuard
import Harness.Proofs.Guarantees.ReplyHistoryTurns

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ReplyHistory

open Kernel.Spec.Machine (dword)
open Harness.Spec.Headline Harness.Spec.ServiceSlot
open JobChannel (Bytes)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open ServiceObservable (JournalQuiet)

attribute [local irreducible] Harness.Spec.Runtime.Run.state

def Decision (r : KernelRun) (a stop wire needed : Nat) (accept : Bool) : Prop :=
  ∃ d e, d < e ∧ e < stop ∧ Guard r a d wire needed accept ∧
    serviceArrival r d ServiceSite.deliverResume = true ∧
    (if accept then dword (r.state (d+1)).cpu 2 ≠ 0 else dword (r.state (d+1)).cpu 2 = 0) ∧
    (r.state e).cpu.RIP = pcAt ServiceSite.deliverBranch ∧
    (accept = false → serviceArrival r e ServiceSite.postFailure = true)

variable {r : KernelRun} {k n i l m f : Nat} {loop : Main.Loop}
  {q raw body : Bytes} {x : TlsExchange} {accept : Bool} {next : History.State}

def AtWriter (r : KernelRun) (f : Nat) (accept : Bool) : Prop :=
  if accept then serviceArrival r f CodePort.replyHead.site = true
  else (r.state f).cpu.RIP = pcAt ServiceSite.postFailure ∧
    serviceArrival r f ServiceSite.unavailable = true

private theorem Returned.clear (h : Returned r k n i l loop q raw x)
    (quiet : JournalQuiet r (k+l) f) : Quiet r (k+l-1) f := by
  have post := (ServiceObservable.arrival_iff.mp h.post.post).2.2
  have active := h.earlier
  apply Quiet.join (j := k+l-1+1)
  · apply Quiet.step <;> rw [post] <;> decide
  · intro u lo hi
    have q := quiet u (by omega) hi
    exact ⟨q.read,q.post⟩

theorem Returned.observe (h : Returned r k n i l loop q raw x)
    (decided : Reached (History.check loop.history q).1 raw →
      Decision r (k+l-1) (k+m) (History.check loop.history q).2.length
        (Decode.fn raw).2.length accept)
    (lo : k+m ≤ f) (hi : f < k+n) (site : AtWriter r f accept)
    (quiet : JournalQuiet r (k+l) f)
    (prior : Pipes.sent r k (f+1-k) .reply = Pipes.sent r k i .reply) :
    Observation historyCheck r k n i loop.history q x accept := by
  obtain ⟨ok,eq,_⟩ := h.post.success h.nonempty
  unfold Observation
  rw [← eq]
  intro reached
  obtain ⟨d,e,de,stop,⟨b,c,ab,bc,cd,hit,regs,src,dst⟩,back,len,branch,jump⟩ := decided reached
  have active := h.earlier
  refine ⟨k+l-1,b,c,d,e,f,h.started,h.post.order,ab,bc,cd,de,by omega,hi,
    h.post.post,ok,hit,?_,src,dst,back,len,branch,?_,?_,?_,prior⟩
  · rw [h.tried.body]
    exact regs
  · cases accept with
    | false => exact ⟨jump rfl,site⟩
    | true => exact site
  · intro t early late
    rcases Nat.lt_or_ge t (k+l-1) with inside | after
    · exact h.post.single t early inside
    · exact (h.clear quiet t after late).2
  · rw [show k+l-1+1-k = l by omega]
    exact h.prior

theorem Returned.accepted (h : Returned r k n i l loop q raw x)
    (convert : History.reply Decode.fn (History.check loop.history q).1 raw = (next,body))
    (nonempty : body ≠ []) (lo : k+l ≤ f) (hi : f < k+n)
    (site : serviceArrival r f CodePort.replyHead.site = true)
    (quiet : JournalQuiet r (k+l) f)
    (prior : Pipes.sent r k (f+1-k) .reply = Pipes.sent r k i .reply) :
    Accepted r k n (Pipes.sent r k i .reply) loop.history q x.reads.reverse next body := by
  obtain ⟨_,eq,used,_⟩ := h.post.success h.nonempty
  have active := h.earlier
  exact ⟨h.tried.admitted,h.post.valid,used,eq ▸ h.nonempty,eq ▸ convert,
    frame_ok convert nonempty,h.post.passed (e := f) h.started h.nonempty (by omega)
      hi site (h.clear quiet) h.before prior⟩

end Harness.Proofs.ReplyHistory
