import Harness.Proofs.ProcessTransportPollJournalLoop
import Harness.Proofs.ProcessTransportPollJournalTailSpec
import Harness.Proofs.Broker.ScratchSpace

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.PacketFilter
open Kernel.Spec.Platform
open _root_.Harness.Proofs.Headline.Transport
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {origin k n t d j : Nat} {s root : Slot.CPU} {cfg : FilterConfig}
    {z₀ z : Socket} {vs : List CoreTransfer.Word}

theorem Point.journalAvailable (q : Point root s cfg z₀ z 0x76e (d+26) vs)
    (e : JournalExecution r k t) (h : JournalLinked origin r k n t cfg z s) :
    JournalAdvance origin r k n t cfg (Exit root cfg z₀ (d+26) vs) := by
  obtain ⟨_,_,_,f⟩ := q.here.frame
  obtain ⟨ptr,free,dist⟩ := f.bank.free.reserve (n := d+18) (i := 8)
  have low := free.low
  have room : Binary.floor + 64 ≤ (stackPtr s).toNat := by omega
  obtain ⟨x,y,a,w,call,cont⟩ := availableCall (n := d+18) (physicalEnv r k t) f q.access
  refine e.follow h (w.join call.cert) (by rw [call.request.pos.ip]; decide) ?_
  intro l ha
  rcases ha.clockQuiet e.horizon e.view e.dispatch call with done |
      ⟨m,b,value,lt,hb,edge,response,quiet⟩
  · exact .inl done
  obtain ⟨u,walk,atU,sp,saved,delta⟩ := cont b value edge response
  have current := q.stack (size := 64) atU sp saved delta room
  have dest : JournalTarget u.RIP := by rw [atU.ip]; split <;> decide
  refine JournalAdvance.before (Nat.le_of_lt lt) quiet (e.follow hb walk dest ?_)
  intro i hu
  split at current
  · obtain ⟨v,path,iter,keep⟩ := beginLoop current.pos
    have first : Round root v cfg z₀ z 0x785 (d+26) 0 vs :=
      ⟨current.readOnly path (keep 4 (by decide)) (keep 5 (by decide)),iter⟩
    exact e.follow hu path.walk first.journalTarget (fun hv => first.journalLoop e hv (by decide))
  · obtain ⟨v,err,failed⟩ := availableFailure current
    exact e.follow hu err failed.journalTarget (fun hv => JournalAdvance.here hv (.inr failed))

theorem JournalExecution.body (e : JournalExecution r k t) (h : JournalLinked origin r k n t cfg z s)
    (frame : Launch.Machine.Frame s 0x75d (d+35) vs) (snapshot : Snapshot s cfg z) :
    JournalAdvance origin r k n t cfg (Exit s cfg z (d+26) vs) := by
  obtain ⟨a,walk,here,delta⟩ := start (n := d+26) frame
  exact e.follow h walk here.journalTarget (fun ha => (snapshot.enter here delta).journalAvailable e ha)

theorem JournalExecution.finish (e : JournalExecution r k t) (tail : JournalTailCall r k t cfg)
    (h : JournalLinked origin r k n t cfg z s) (frame : Launch.Machine.Frame s 0x75d (d+35) (pcAt j :: vs))
    (snapshot : Snapshot s cfg z) (limit : (pcAt j).toNat < 0x100100000)
    (safe : SafeReturn (pcAt j)) (target : JournalTarget (pcAt j)) :
    JournalCut r origin t ∨ ∃ m u z', n < m ∧ JournalLinked origin r k m t cfg z' u ∧
      (z.phase = .online → Online s u j vs cfg z z') ∧
      (z.phase = .sentSyn → j = 0x3b1 → Opening s u vs cfg z z') ∧
      NoSend r (k+n) (k+m) := by
  rcases e.body h frame snapshot with done | ⟨i,a,w,le,ha,exit,quiet⟩
  · exact .inl done
  rcases tail (d := d) ha frame exit limit safe target with done | ⟨m,u,v,lt,hu,onl,opn,after⟩
  · exact .inl done
  · exact .inr ⟨m,u,v,Nat.lt_of_le_of_lt le lt,hu,onl,opn,quiet.join after⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
