import Harness.Proofs.ProcessTransportPollAdvance
import Harness.Proofs.ProcessTransportPollJournalReply

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.PacketFilter
open Kernel.Spec.Platform
open _root_.Harness.Proofs.Headline.Transport
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

structure JournalExecution (r : KernelRun) (k t : Nat) : Prop where
  horizon : Horizon r k t
  run : Simulates r k t
  view : ViewAt r k t
  dispatch : Dispatches r k t
  send : JournalSendSegment

def JournalAdvance (origin : Nat) (r : KernelRun) (k n t : Nat) (cfg : FilterConfig)
    (post : Socket → Slot.CPU → Prop) : Prop :=
  JournalCut r origin t ∨ ∃ m u z, n ≤ m ∧ JournalLinked origin r k m t cfg z u ∧ post z u ∧ NoSend r (k+n) (k+m)

variable {r : KernelRun} {origin k n m t d count : Nat} {s u root : Slot.CPU} {cfg : FilterConfig}
    {z₀ z : Socket} {vs : List CoreTransfer.Word} {post : Socket → Slot.CPU → Prop}

theorem JournalAdvance.here (h : JournalLinked origin r k n t cfg z s) (res : post z s) : JournalAdvance origin r k n t cfg post :=
  .inr ⟨n,s,z,Nat.le_refl _,h,res,.empty⟩

theorem JournalAdvance.before (le : n ≤ m) (quiet : NoSend r (k+n) (k+m))
    (next : JournalAdvance origin r k m t cfg post) : JournalAdvance origin r k n t cfg post := by
  rcases next with done | ⟨j,a,w,mj,last,res,q⟩
  · exact .inl done
  · exact .inr ⟨j,a,w,Nat.le_trans le mj,last,res,quiet.join q⟩

theorem JournalExecution.follow (e : JournalExecution r k t) (h : JournalLinked origin r k n t cfg z s)
    (path : CertWalk s u) (target : JournalTarget u.RIP)
    (next : ∀ {m}, JournalLinked origin r k m t cfg z u → JournalAdvance origin r k m t cfg post) :
    JournalAdvance origin r k n t cfg post := by
  rcases h.walkQuiet e.horizon e.run path target with done | ⟨j,le,last,quiet⟩
  · exact .inl done
  · exact JournalAdvance.before le quiet (next last)

theorem ReadyReply.journalEmit (q : ReadyReply root s cfg z₀ z (d+26) count vs)
    (e : JournalExecution r k t) (h : JournalLinked origin r k n t cfg z s) :
    JournalAdvance origin r k n t cfg (Outcome root cfg z₀ (d+26) count vs) := by
  obtain ⟨_,_,_,frame⟩ := q.here.frame
  obtain ⟨peer,params⟩ := q.peer
  rcases journalReply (d := d+6) h e.horizon e.run e.view e.dispatch e.send frame
      q.access q.route q.socket params q.seq q.phase with done | ⟨j,b,ok,lt,last,back,quiet⟩
  · exact .inl done
  refine .inr ⟨j,b,replied cfg z peer ok,Nat.le_of_lt lt,last,?_,quiet⟩
  cases ok with
  | false => exact .inr (.inr (q.failed back))
  | true => exact .inl (q.success back last.reach)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
